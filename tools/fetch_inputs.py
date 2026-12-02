"""Fetch the three cited data files and check their pinned SHA-256 before use."""
import argparse
import hashlib
import os
from pathlib import Path
import tempfile
from urllib.request import urlopen

KAYE="https://raw.githubusercontent.com/bryankaye1/bayesian-analysis-of-fluorescent-lifetime-data/f0db816995ea2aede852547dee251d82be36492e/low_photon/"
NMR="https://raw.githubusercontent.com/ARTS-Laboratory/Dataset-time-domain-NMR-hydrocarbon-and-fuel-relaxometry/b42b70089bf97f75e3062b1487f77cd35e85f800/v2/data/"
SOURCES=[
    (KAYE,"currentIRF.mat","0714ef383081ee6ce820bb832a1344282a4fcb7ee28d7513f3d78527f946b23d"),
    (KAYE,"sampled_decay_counts50to100000_300samples.mat","1e0388f75840e3be8738728e6b0206aa53922729af4772702799d5388f0f8d25"),
    (NMR,"validationData.xlsx","821c46568fd46f2843276c4785447f9c086e89d3bfeea5ee758f88f48fd8a5db")]
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    out=p.parse_args().directory
    out.mkdir(parents=True,exist_ok=True)
    for base,name,sha in SOURCES:
        f=out/name
        if f.is_file():
            if hashlib.sha256(f.read_bytes()).hexdigest()!=sha:
                raise ValueError("Existing file has a different checksum: "+name)
        else:
            with urlopen(base+name,timeout=120) as resp:
                data=resp.read()
            if hashlib.sha256(data).hexdigest()!=sha: raise ValueError("Unexpected upstream content: "+name)
            with tempfile.NamedTemporaryFile(dir=out,delete=False) as tmp:
                tmp.write(data)
            try: os.replace(tmp.name,f)
            finally: Path(tmp.name).unlink(missing_ok=True)
        print(sha,name)
if __name__=="__main__":
    main()
