"""Compute the two panels from the specified designs. Run with Python, NumPy and Matplotlib."""
import csv
from pathlib import Path
from statistics import NormalDist

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import ScalarFormatter, PercentFormatter

OUT = Path(__file__).resolve().parent
NORMAL = NormalDist()
Z_SIZE = NORMAL.inv_cdf(.95)
Z_POWER = NORMAL.inv_cdf(.80)
FAMILIES = (4, 12, 64)


def design_vectors(b):
    """In the whitened coordinates the first derivative is -sqrt(p)."""
    times = np.array([1 / b, 1, b])
    p = np.array([1 / b, 1 - 2 / b, 1 / b])
    root_p = np.sqrt(p)

    def projected(f):
        return root_p * (f - np.dot(p, f))

    return projected(times / 2), projected(np.expm1(times) / times), projected(-1 / times)


def cosine(a, b):
    return np.dot(a, b) / (np.linalg.norm(a) * np.linalg.norm(b))


def aperture(design):
    jet, left, right = design_vectors(design)
    return min(cosine(jet, left), cosine(jet, right))


def inflation(k, c):
    e = (k - 1) / (k + 1)
    if e <= c:
        return 1.
    return (1 - e * c)**2 / ((1 - e**2) * (1 - c**2))


def power(s, penalty):
    return NORMAL.cdf(np.sqrt(s / penalty) * (Z_SIZE + Z_POWER) - Z_SIZE)


def write_table(name, header, rows):
    with (OUT / name).open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    caps = np.geomspace(1, 100, 241)
    ratios = np.linspace(0, 7, 281)
    apertures = [aperture(b) for b in FAMILIES]
    grid_budget = [[inflation(k, c) for k in caps] for c in apertures]
    envelope = (caps + 1)**2 / (4 * caps)
    nominal = [power(s, 1) for s in ratios]
    physical = [power(s, 5) for s in ratios]
    write_table("fixed-designs.csv", ["b", "zero_rate_cosine", "infinite_rate_cosine", "c_star"], (
        [b, cosine(jet, left), cosine(jet, right), c] for b, c in zip(FAMILIES, apertures)
        for jet, left, right in [design_vectors(b)]))
    write_table("covariance-budget.csv", ["K"] + [f"b{b}" for b in FAMILIES] + ["across_design_supremum"],
                zip(caps, *grid_budget, envelope))
    write_table("gaussian-power.csv", ["budget_in_local_units", "local_prediction", "global_worst_power"],
                zip(ratios, nominal, physical))

    mpl.rcParams.update({"font.size": 8.8, "font.family": "DejaVu Sans", "pdf.fonttype": 42,
                         "svg.hashsalt": "round7-aperture-power", "axes.spines.top": False,
                         "axes.spines.right": False, "axes.axisbelow": True})
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.25, 3.18), layout="constrained")
    ink, teal, rust, purple = "#263642", "#087E80", "#B3532D", "#66558A"
    for b, curve, color, ls in zip(FAMILIES, grid_budget, (rust, purple, teal), ("-.", "--", "-")):
        ax.plot(caps, curve, lw=1.8, color=color, linestyle=ls, label=fr"$b={b}$")
    ax.plot(caps, envelope, color=ink, lw=1.4, ls=":", label="Across-design ceiling")
    ax.set(xscale="log", yscale="log", xlim=(1, 100), ylim=(.9, 31),
           xlabel=r"Relative condition cap $K$", ylabel="Largest leading budget ratio")
    ax.set_xticks([1, 3, 10, 30, 100])
    ax.set_yticks([1, 2, 5, 10, 25])
    ax.xaxis.set_major_formatter(ScalarFormatter())
    ax.yaxis.set_major_formatter(ScalarFormatter())
    ax.legend(loc="upper left", frameon=False, fontsize=7.6)

    bx.plot(ratios, nominal, color=rust, lw=1.8, ls="--", label="Local prediction")
    bx.plot(ratios, physical, color=teal, lw=2, label="Global worst case")
    bx.hlines(.80, 0, 5, color=ink, lw=.8, ls=":")
    for s in (1, 5):
        value = power(s, 5)
        bx.vlines(s, 0, value, color=ink, lw=.8, ls=":")
        bx.plot(s, value, "o", color=teal, ms=4.4)
    bx.annotate("29.7%", (1, power(1, 5)), xytext=(6, -9), textcoords="offset points", color=teal)
    bx.annotate("80%", (5, .80), xytext=(4, -14), textcoords="offset points", color=teal)
    bx.set(xlim=(0, 7), ylim=(0, 1.02), xlabel="Repetitions / local 80%-power budget",
           ylabel="Limiting detection power")
    bx.set_xticks([0, 1, 2, 3, 4, 5, 6, 7])
    bx.yaxis.set_major_formatter(PercentFormatter(xmax=1, decimals=0))
    bx.legend(loc="lower right", frameon=False, fontsize=7.6)
    ax.set_title("A   Approaching the budget ceiling", loc="left", fontsize=9.4, fontweight="bold")
    bx.set_title("B   Cost of a remote component", loc="left", fontsize=9.4, fontweight="bold")
    for axis in (ax, bx):
        axis.grid(axis="y", color="#DDE2E4", linewidth=.65)
        axis.tick_params(which="both", color="#89959B")
    for ext, metadata in (("pdf", {"CreationDate": None, "ModDate": None}), ("svg", {"Date": None})):
        fig.savefig(OUT / f"covariance-power.{ext}", metadata=metadata)
    plt.close(fig)


if __name__ == "__main__":
    main()

