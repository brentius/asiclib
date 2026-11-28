"""Fetch the ASAP7 RVT TT standard-cell Liberty files (BSD-3, from OpenROAD-flow-scripts) into asap7/."""
import gzip
import urllib.request
from pathlib import Path

BASE = "https://raw.githubusercontent.com/The-OpenROAD-Project/OpenROAD-flow-scripts/master/flow/platforms/asap7/lib/NLDM/"
FILES = ["asap7sc7p5t_AO_RVT_TT_nldm_211120.lib.gz", "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib.gz",
         "asap7sc7p5t_OA_RVT_TT_nldm_211120.lib.gz", "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib.gz",
         "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib"]
out = Path(__file__).resolve().parent / "asap7"
out.mkdir(exist_ok=True)
for f in FILES:
    data = urllib.request.urlopen(urllib.request.Request(BASE + f, headers={"User-Agent": "python"}), timeout=300).read()
    if f.endswith(".gz"):
        data, f = gzip.decompress(data), f[:-3]
    (out / f).write_bytes(data)
    print(out / f, len(data))
