"""ns_mu datapath difftest: the real configuration image and point stream.

    python datapath.py stim  [--grid N] [--out DIR]   # writes DIR/stim.txt and DIR/golden.npz
    asiclib difftest nsv3_ii10.toml --stimulus DIR/stim.txt --trace DIR/trace.txt --timeout 7200
    python datapath.py check [--out DIR]              # the model's trace against the golden results

`stim` replays what ns-accel's cocotb grid test (code/tests/v3/tb_top.py,
`grid_mode`) does, one row per clock cycle: reset, every configuration chain
and register from `vectors.config_image`, the point generator set to an N x N
grid, a counter clear, start, enough idle cycles for the run to drain, then a
read of every status register. `asiclib difftest` drives the Lean model and
iverilog with it cycle by cycle and compares every output bit.

`check` then compares the Lean model's own trace with the bit-exact reference
(`vectors.reference`, NUMERICS_SPEC 1.0): every head beat (u, v, p jets),
every residual, their spacing (II), and the status registers (count,
reductions, saturation counters). So the generated model is checked against
the RTL simulator *and* against the numerics spec, on real data.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
NS = (HERE / "../../../ns-accel").resolve()
for p in (NS / "sim/numerics", NS / "sim/reference", NS / "code/rtl/v3/gen", NS / "code/tests/v3"):
    sys.path.insert(0, str(p))

import cfg_map as cm  # noqa: E402
import vectors as vx  # noqa: E402

A_W, R_W, CFG_W, II = 22, 24, 72, 10
INPUTS = ["rst", "cfg_we", "cfg_addr", "cfg_wdata", "s_v", "s_x", "s_y"]
CHAIN_W = {"l0_w": 18, "l0_b": 48, "l0_c": 66, "l1_w": 18, "l1_b": 48, "l2_w": 18, "l2_b": 48, "l3_w": 18, "l3_b": 48}


def pack(values, width: int) -> int:
    m = (1 << width) - 1
    return sum((int(v) & m) << (i * width) for i, v in enumerate(values))


def unpack(bus: int, width: int, n: int) -> list[int]:
    out = []
    for i in range(n):
        v = (bus >> (i * width)) & ((1 << width) - 1)
        out.append(v - (1 << width) if v >> (width - 1) else v)
    return out


class Stim:
    def __init__(self):
        self.rows: list[dict] = []
        self.addr = 0
        self.notes: list[tuple[int, str]] = []

    def cycle(self, **kw):
        row = dict(rst=0, cfg_we=0, cfg_addr=self.addr, cfg_wdata=0, s_v=0, s_x=0, s_y=0)
        row.update(kw)
        self.addr = row["cfg_addr"]
        self.rows.append(row)

    def idle(self, n: int):
        for _ in range(n):
            self.cycle()

    def write(self, addr: int, data: int):
        self.cycle(cfg_we=1, cfg_addr=addr, cfg_wdata=int(data) & ((1 << CFG_W) - 1))

    def read(self, addr: int, tag: str):
        """Hold `addr` for READ_LAT cycles; cfg_rdata is sampled in the cycle after."""
        for _ in range(cm.READ_LAT):
            self.cycle(cfg_addr=addr)
        self.notes.append((len(self.rows), tag))   # the row whose sampled output carries the value
        self.cycle(cfg_addr=addr)

    def text(self) -> str:
        return " ".join(INPUTS) + "\n" + "".join(" ".join(str(r[k]) for k in INPUTS) + "\n" for r in self.rows)


# status counter -> model counter name prefixes (as in code/tests/v3/tb_top.py)
GROUPS = {"sat_l0": ["pre0.z"], "sat_s0": ["post0."], "sat_l1": ["pre1."], "sat_t1": ["g1", "post1."],
          "sat_l2": ["pre2."], "sat_t2": ["g2", "post2."], "sat_l3": ["pre3."], "sat_res": ["rx", "ry", "rc"],
          "ovf": ["acc_overflow"]}


def model_groups(counts: dict) -> dict:
    return {g: sum(v for k, v in counts.items()
                   if any(k == p or (p.endswith(".") and k.startswith(p)) for p in prefixes))
            for g, prefixes in GROUPS.items()}


def chain_word(name, w):
    return pack(w, A_W) if name == "l0_c" else int(w)


def build(n: int):
    params, plan, _ = vx.setup()
    gen = vx.grid_gen_cfg(params, plan, n)
    xq = vx.grid_points(gen)
    ref = vx.reference(params, plan, xq)
    cfg = vx.config_image(params, plan)
    s = Stim()
    for _ in range(5):
        s.cycle(rst=1)
    s.idle(3)
    for name, words in cfg["chains"].items():
        for w in reversed(words):
            s.write(cm.CHAIN_ADDR[name], chain_word(name, w))
    for name, v in cfg["regs"].items():
        s.write(cm.REG_ADDR[name], v)
    for f in ("x0", "dx", "y0", "dy", "nx", "ny"):
        s.write(cm.REG_ADDR[f"gen_{f}"], getattr(gen, f))
    s.idle(6)
    for name, words in cfg["chains"].items():
        s.read(cm.CHAIN_ADDR[name], f"chain:{name}:{chain_word(name, words[-1]) & ((1 << CHAIN_W[name]) - 1)}")
    s.write(cm.CTRL_ADDR, 0b100)        # clear reductions and counters
    s.idle(1)
    start = len(s.rows)
    s.write(cm.CTRL_ADDR, 0b001)        # start, grid mode
    s.idle(n * n * II + 600)            # the run and its drain (busy is checked to have fallen)
    end = len(s.rows)
    for k, a in cm.STATUS_ADDR.items():
        s.read(a, f"status:{k}")
    return s, ref, start, end


def cmd_stim(args):
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    s, ref, start, end = build(args.grid)
    (out / "stim.txt").write_text(s.text(), encoding="utf-8")
    np.savez_compressed(out / "golden.npz", out=np.array([0]), r=ref["r"],
                        head=np.stack([ref["out"][k][:, i] for i in range(3) for k in vx.bx.SLOTS], 1),
                        notes=np.array([f"{r} {t}" for r, t in s.notes]), start=start, end=end,
                        grid=args.grid, red=np.array([repr(ref["red"])]), counts=np.array([repr(ref["counts"])]))
    print(f"{len(s.rows)} cycles ({args.grid}x{args.grid} grid, run starts at cycle {start}) -> {out / 'stim.txt'}")


def cmd_check(args):
    import ast
    out = Path(args.out)
    g = np.load(out / "golden.npz")
    lines = (out / "trace.txt").read_text().splitlines()
    names = lines[0].split()
    rows = [dict(zip(names, l.split())) for l in lines[1:]]
    head, r, r_cycle = [], [], []
    for c, row in enumerate(rows):
        if row["dbg_head_v"] == "1":
            head.append(unpack(int(row["dbg_head_d"], 2), A_W, 12))
        if row["dbg_r_v"] == "1":
            r.append(unpack(int(row["dbg_r"], 2), R_W, 3))
            r_cycle.append(c)
    n = int(g["grid"]) ** 2
    fails = []
    if len(head) != n or len(r) != n:
        fails.append(f"{len(head)} head beats and {len(r)} residuals, expected {n}")
    else:
        bad = np.argwhere(np.array(head) != g["head"])
        if bad.size:
            fails.append(f"head mismatch at (point, field) {bad[:5].tolist()}")
        bad = np.argwhere(np.array(r) != g["r"])
        if bad.size:
            fails.append(f"residual mismatch at {bad[:5].tolist()}")
        gaps = set(np.diff(r_cycle).tolist())
        if gaps != {II}:
            fails.append(f"residual spacing {gaps}, expected {II}")
    if rows[int(g["end"]) - 1]["busy"] != "0":
        fails.append("still busy at the end of the run window")
    red, counts = ast.literal_eval(str(g["red"][0])), ast.literal_eval(str(g["counts"][0]))
    want_groups = model_groups(counts)
    status = {}
    for note in g["notes"]:
        row, tag = str(note).split(" ", 1)
        val = int(rows[int(row)]["cfg_rdata"], 2)
        kind, rest = tag.split(":", 1)
        if kind == "chain":
            name, want = rest.split(":")
            if val != int(want):
                fails.append(f"chain {name} readback {val}, expected {want}")
        else:
            status[rest] = val
    want = {"count": n}
    for c, name in zip("xyc", ("r_x", "r_y", "r_c")):
        want[f"sumsq_{c}"] = red[name]["sum_sq"]
        want[f"max_{c}"] = red[name]["max_abs"]
        want[f"arg_{c}"] = red[name]["argmax"]
    want.update(want_groups)
    for k, v in want.items():
        if status.get(k) != int(v):
            fails.append(f"status {k} = {status.get(k)}, expected {v}")
    print(f"{n} points: {len(head)} head beats, {len(r)} residuals, {len(status)} status registers checked "
          f"against vectors.reference")
    print("\n".join(fails) if fails else "MODEL MATCHES THE BIT-EXACT REFERENCE")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("stim")
    p.add_argument("--grid", type=int, default=5)
    p.add_argument("--out", default="datapath")
    p.set_defaults(func=cmd_stim)
    p = sub.add_parser("check")
    p.add_argument("--out", default="datapath")
    p.set_defaults(func=cmd_check)
    args = ap.parse_args()
    return args.func(args) or 0


if __name__ == "__main__":
    sys.exit(main())
