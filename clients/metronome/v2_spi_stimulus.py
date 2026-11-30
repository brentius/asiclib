"""Generate Metronome v2 host transactions for netlist state matching."""

import argparse
from pathlib import Path
from random import Random


def stimulus() -> str:
    rng = Random(20261115)
    rows = ["ui_in uio_in ena rst_n"]

    def cycle(sck: int = 0, cs_n: int = 1, mosi: int = 0, rst_n: int = 1) -> None:
        # The host uses ui_in[2:0]. The other input pins carry events.
        ui_in = (rng.getrandbits(5) << 3) | (mosi << 2) | (cs_n << 1) | sck
        rows.append(f"{ui_in} {rng.getrandbits(8)} 1 {rst_n}")

    def transfer(command: int, address: int, payload: list[int]) -> None:
        for byte in [command, address >> 8, address & 0xff, *payload]:
            for bit in range(7, -1, -1):
                mosi = (byte >> bit) & 1
                cycle(0, 0, mosi)
                cycle(1, 0, mosi)
        for _ in range(6):
            cycle()

    for _ in range(4):
        cycle(rst_n=0)
    for _ in range(6):
        cycle()
    transfer(0xff, 0, [])
    transfer(0x02, 0x2000, [0x55, 0xaa, 0x01, 0x80, 0x96, 0x69, 0xff, 0x18])
    transfer(0x02, 0x2410, [0x37, 0x81, 0x07])
    transfer(0x03, 0x2404, [0, 0])
    transfer(0x03, 0x1000, [0])
    for _ in range(32):
        cycle()
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(stimulus(), encoding="utf-8")
