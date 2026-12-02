"""Describe channel covariance in five separately re-probed TD-NMR curves.

Requires NumPy. Download validationData.xlsx from the pinned original dataset.
This descriptive calculation cannot calibrate the known-covariance Gaussian test.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import numpy as np


DATA_SHA256 = "821c46568fd46f2843276c4785447f9c086e89d3bfeea5ee758f88f48fd8a5db"
DATA_URL = ("https://raw.githubusercontent.com/ARTS-Laboratory/"
            "Dataset-time-domain-NMR-hydrocarbon-and-fuel-relaxometry/"
            "b42b70089bf97f75e3062b1487f77cd35e85f800/v2/data/validationData.xlsx")
SHEET_NS = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
REQUESTED_TIMES = (0.5, 1.0, 1.5)
COLUMNS = "CDEFG"


def read_toluene(path):
    if sha256(path.read_bytes()).hexdigest() != DATA_SHA256:
        raise ValueError("Workbook checksum differs from the pinned release.")
    with ZipFile(path) as workbook:
        shared_strings = ET.fromstring(workbook.read("xl/sharedStrings.xml"))
        names = [node.find("s:t", SHEET_NS).text for node in shared_strings]
        sheet = ET.fromstring(workbook.read("xl/worksheets/sheet1.xml"))
    header = sheet.find(".//s:c[@r='C2']/s:v", SHEET_NS)
    if names[int(header.text)] != "toluene":
        raise ValueError("Unexpected sample header.")
    all_times, vectors = [], []
    for row in sheet.findall(".//s:row", SHEET_NS)[2:]:
        n = row.attrib["r"]
        cells = {cell.attrib["r"]: cell.find("s:v", SHEET_NS) for cell in row}
        all_times.append(float(cells["B"+n].text))
        vectors.append([float(cells[column+n].text) for column in COLUMNS])
    return np.array(all_times), np.array(vectors)


def describe(path):
    times, vectors = read_toluene(path)
    indices = [int(np.argmin(np.abs(times-t))) for t in REQUESTED_TIMES]
    observations = vectors[indices].T
    covariance = np.cov(observations, rowvar=False, ddof=1)
    correlation = np.corrcoef(observations, rowvar=False)
    offdiag = np.triu_indices(len(indices), k=1)
    sensitivity = np.array([
        np.corrcoef(np.delete(observations, i, axis=0), rowvar=False)[offdiag]
        for i in range(len(observations))
    ])
    result = {
        "source": DATA_URL,
        "workbook_sha256": DATA_SHA256,
        "sample": "toluene",
        "number_of_acquisitions": len(observations),
        "channel_times_s": times[indices].tolist(),
        "sample_covariance_volts_squared": covariance.tolist(),
        "sample_correlation": correlation.tolist(),
        "leave_one_acquisition_out_pair_order": list(zip(*[x.tolist() for x in offdiag])),
        "leave_one_acquisition_out_correlation_range": [sensitivity.min(axis=0).tolist(),
                                                         sensitivity.max(axis=0).tolist()],
        "diagonal_relative_sample_condition_number": float(np.linalg.cond(correlation)),
    }
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path, help="Pinned validationData.xlsx")
    print(json.dumps(describe(parser.parse_args().workbook), indent=2))

