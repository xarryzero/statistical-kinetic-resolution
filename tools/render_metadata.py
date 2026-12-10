"""Render local citation, deposit metadata and README links from confirmed identifiers."""
import argparse
import json
from pathlib import Path
import re
from urllib.parse import urlsplit

TITLE="Global statistical resolution of positive kinetic mixtures under correlated measurements"
SOFTWARE=TITLE+" — software and mathematical certificates"
VERSION="1.1.0"
PEOPLE=[("Kaizhe","Zhang","School of Energy and Environment, City University of Hong Kong, Hong Kong SAR, China","0009-0007-5676-122X"),
        ("Mingkang","Zhao","School of Physics and Astronomy, Sun Yat-sen University, China","0009-0003-4485-8092")]
FIELDS=("repository_url","software_version_doi","software_concept_doi","paper_doi","arxiv_id")
KEYWORDS=["kinetic inverse problems","positive mixtures","statistical resolution","correlated measurements","Lean 4","reproducible research"]
KAYE="https://github.com/bryankaye1/bayesian-analysis-of-fluorescent-lifetime-data/tree/f0db816995ea2aede852547dee251d82be36492e"
NMR="https://github.com/ARTS-Laboratory/Dataset-time-domain-NMR-hydrocarbon-and-fuel-relaxometry/tree/b42b70089bf97f75e3062b1487f77cd35e85f800"

def validate(data):
    if set(data)!=set(FIELDS): raise ValueError("Unexpected or missing release-links keys.")
    for key,v in data.items():
        if v is None: continue
        if not isinstance(v,str) or v!=v.strip(): raise ValueError(key)
        if key.endswith("_doi") and (not re.fullmatch(r"10\.\d{4,9}/[A-Za-z0-9._()/:;-]+",v) or v.lower() in {"10.5281/zenodo.24566956","10.5281/zenodo.24567773"}):
            raise ValueError("Supply the confirmed DOI for this work: "+key)
        if key=="arxiv_id" and (not re.fullmatch(r"\d{4}\.\d{4,5}(v[1-9]\d*)?",v) or v.split("v")[0]=="2611.36950"):
            raise ValueError("Supply the confirmed arXiv ID for this paper.")
        if key=="repository_url":
            parsed=urlsplit(v)
            if parsed.scheme!="https" or parsed.netloc!="github.com" or parsed.query or parsed.fragment or not re.fullmatch(r"/[\w.-]+/[\w.-]+/?",parsed.path) or parsed.path.rstrip("/").lower()=="/xarryzero/kinetic-rate-resolution":
                raise ValueError("Supply the canonical HTTPS GitHub repository URL for this software.")
    dois=[v.lower() for key,v in data.items() if key.endswith("_doi") and v]
    if len(set(dois))!=len(dois): raise ValueError("Version, concept and Zenodo preprint DOIs identify distinct records.")
    return data

def render(data,template):
    data=validate(data)
    def fmt(v): return json.dumps(v,ensure_ascii=False)
    cff=["cff-version: 1.2.0","message: "+fmt("If you use this software, please cite this version and the accompanying paper."),"type: software","title: "+fmt(SOFTWARE),"version: "+fmt(VERSION),"authors:"]
    cff.insert(cff.index("authors:"), "license: MIT")
    authors=[]
    for given,family,aff,orcid in PEOPLE:
        cff.extend(["  - family-names: "+fmt(family),"    given-names: "+fmt(given),"    affiliation: "+fmt(aff),"    orcid: "+fmt("https://orcid.org/"+orcid)])
        authors.append({"name":family+", "+given,"affiliation":aff,"orcid":orcid})
    cff.append("keywords: "+fmt(KEYWORDS))
    if data["repository_url"]: cff.append("repository-code: "+fmt(data["repository_url"]))
    if data["software_version_doi"]: cff.append("doi: "+fmt(data["software_version_doi"]))
    if data["software_concept_doi"]:
        cff.extend(["identifiers:","  - type: doi","    value: "+fmt(data["software_concept_doi"]),"    description: "+fmt("Concept DOI covering all versions of this software")])
    if data["paper_doi"]:
        cff.extend(["preferred-citation:", "  type: article", "  title: " + fmt(TITLE),
                    "  doi: " + fmt(data["paper_doi"]), "  year: 2026", "  authors:"])
        for given, family, affiliation, orcid in PEOPLE:
            cff.extend(["    - family-names: " + fmt(family), "      given-names: " + fmt(given),
                        "      affiliation: " + fmt(affiliation), "      orcid: " + fmt("https://orcid.org/" + orcid)])
    related=[{"identifier":"10.5281/zenodo.24566956","relation":"references"},{"identifier":"10.1371/journal.pone.0169337","relation":"references"},
             {"identifier":KAYE,"relation":"requires"},{"identifier":NMR,"relation":"requires"}]
    if data["repository_url"]: related.append({"identifier":data["repository_url"].rstrip("/")+"/tree/v"+VERSION,"relation":"isIdenticalTo"})
    if data["paper_doi"]: related.append({"identifier":data["paper_doi"],"relation":"isSupplementTo"})
    if data["arxiv_id"]: related.append({"identifier":"https://arxiv.org/abs/"+data["arxiv_id"],"relation":"isSupplementTo"})
    zen={"title":SOFTWARE,"version":VERSION,"upload_type":"software","license":"mit","access_right":"open","description":"Lean 4 proofs, numerical certificates, editable plots and reproducibility scripts for statistical resolution of positive kinetic mixtures under correlated measurements. Version 1.1.0 includes 181 Lean files, 932 explicit theorem or lemma declarations and 1,776 kernel theorem constants.","creators":authors,"keywords":KEYWORDS,"related_identifiers":related}
    if data["software_version_doi"] or data["software_concept_doi"]:
        zen["notes"]=" ".join(label+": https://doi.org/"+data[key]+"." for label,key in [("Software version DOI","software_version_doi"),("Software concept DOI","software_concept_doi")] if data[key])
    links=[]
    for key,label in zip(FIELDS,["Software repository","Software version DOI","All software versions","Zenodo preprint DOI","arXiv preprint"]):
        if data[key]:
            url=(data[key] if key=="repository_url" else "https://arxiv.org/abs/"+data[key] if key=="arxiv_id" else "https://doi.org/"+data[key])
            links.append("- ["+label+"]("+url+")")
    linktext="\n".join(links) if links else "The repository, software DOIs, Zenodo preprint DOI and arXiv identifier will be added after assignment."
    return {"CITATION.cff":"\n".join(cff)+"\n",".zenodo.json":json.dumps(zen,ensure_ascii=False,indent=2)+"\n",
            "README.md":template.replace("{{CONFIRMED_LINKS}}",linktext)}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--links",type=Path,required=True)
    p.add_argument("--template",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    for name,s in render(json.loads(a.links.read_text(encoding="utf8")),a.template.read_text(encoding="utf8")).items():
        (a.output/name).write_bytes(s.encode())
if __name__=="__main__":
    main()
