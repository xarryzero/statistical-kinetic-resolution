"""Read GitHub's pinned file tree and verify the blob IDs of the local input files.
No third-party datasets are copied to the project's output directory.
"""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from urllib.request import Request, urlopen

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kaye", type=Path,required=True)
    parser.add_argument("--nmr", type=Path,required=True)
    parser.add_argument("--kaye-git",type=Path,help="Optional retained Git checkout containing the pinned tree")
    parser.add_argument("--nmr-tree",type=Path,help="Optional retained recursive GitHub API tree at its pinned commit")
    parser.add_argument("--nmr-docs",type=Path,help="Folder with the upstream data.md and LICENSE.txt")
    a=parser.parse_args()
    cases=[
        ("bryankaye1/bayesian-analysis-of-fluorescent-lifetime-data",
         "f0db816995ea2aede852547dee251d82be36492e",
         {"low_photon/currentIRF.mat":a.kaye/"currentIRF.mat",
          "low_photon/sampled_decay_counts50to100000_300samples.mat":a.kaye/"sampled_decay_counts50to100000_300samples.mat"}),
        ("ARTS-Laboratory/Dataset-time-domain-NMR-hydrocarbon-and-fuel-relaxometry",
         "b42b70089bf97f75e3062b1487f77cd35e85f800",{"v2/data/validationData.xlsx":a.nmr})]
    results=[]
    for repo,rev,files in cases:
        endpoint=f"https://api.github.com/repos/{repo}/git/trees/{rev}?recursive=1"

        if "bryankaye" in repo and a.kaye_git:
            def git(*args):
                return subprocess.check_output(["git","-C",str(a.kaye_git),*args],text=True,encoding="utf8").strip()
            raw_tree=git("ls-tree","-r",rev).splitlines()
            rows=[line.split(None,3) for line in raw_tree]
            tree={"truncated":False,"sha":git("rev-parse",rev+"^{tree}"),"tree":[dict(type=typ,sha=sha,path=path) for _,typ,sha,path in rows]}
            how="locally retained pinned Git objects"
        elif "ARTS-Laboratory" in repo and a.nmr_tree:
            tree=json.loads(a.nmr_tree.read_text(encoding="utf-8-sig"))
            assert tree["sha"]==rev
            how="retained pinned recursive API tree"
        else:
            with urlopen(Request(endpoint,headers={"User-Agent":"round5-academic-reproducibility"}),timeout=60) as response:
                tree=json.load(response)
            how="fresh pinned recursive API tree"
        assert not tree["truncated"]
        entries={e["path"]:e for e in tree["tree"] if e["type"]=="blob"}
        proofs={}
        for path,f in files.items():
            data=f.read_bytes()
            sha=hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
            assert sha==entries[path]["sha"] and len(data)==entries[path].get("size",len(data))
            proofs[path]={"git_blob":sha,"sha256":hashlib.sha256(data).hexdigest(),"size":len(data)}
        licences=[p for p in entries if any(token in Path(p).name.lower() for token in ("license","licence","copying"))]
        notes={}
        for p in [x for x in (["low_photon/Readme.txt","low_photon/RandomSamplingFitTest.m"] if "bryankaye" in repo else ["v2/data/README.md",*licences]) if x in entries]:

            if "bryankaye" in repo and a.kaye_git:
                raw=(a.kaye/Path(p).name).read_bytes()
            elif "ARTS-Laboratory" in repo and a.nmr_docs:
                raw=(a.nmr_docs/("data.md" if p.endswith("README.md") else Path(p).name)).read_bytes()
            else:
                with urlopen(f"https://raw.githubusercontent.com/{repo}/{rev}/{p}",timeout=60) as resp:
                    raw=resp.read()
            assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==entries[p]["sha"]
            lines=raw.decode("utf8","replace").splitlines()
            notes[p]={"git_blob":entries[p]["sha"],"sha256":hashlib.sha256(raw).hexdigest(),
                      "matched_line_numbers":[i for i,line in enumerate(lines,1) if any(t in line.lower() for t in ("not included","randsample","randperm","renormaliz","five reprobes","attribution-sharealike 4.0"))][:10]}
        results.append({"repository":repo,"commit":rev,"tree":tree["sha"],"endpoint":endpoint,"tree_evidence":how,"complete_tree":True,"blobs":len(entries),"license_filenames":licences,"input_files":proofs,"provenance_documents":notes})
    print(json.dumps(results,indent=2))
if __name__=="__main__":
    main()


