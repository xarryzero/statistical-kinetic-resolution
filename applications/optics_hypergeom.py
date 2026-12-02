"""Semi-synthetic simple random thinning of the public 100,000-photon first draw."""
import argparse
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.stats import hypergeom

from optics import ALPHA, data, solve


def right_tail_exceeds(total, successes, draws, observed, level):
    """Compare an exact hypergeometric survival probability with a rational level."""
    lo = max(0, draws - (total - successes))
    hi = min(draws, successes)
    if observed <= lo:
        return True
    if observed > hi:
        return False
    threshold = math.comb(total, draws) * level.numerator
    denominator = level.denominator
    term = math.comb(successes, observed) * math.comb(total - successes, draws - observed)
    partial = term
    for i in range(observed, hi):
        if partial * denominator > threshold:
            return True
        a = (successes - i) * (draws - i)
        b = (i + 1) * (total - successes - draws + i + 1)
        if a < b and (partial * (b - a) + term * a) * denominator <= threshold * (b - a):
            return False
        term = term * a // b
        partial += term
    return partial * denominator > threshold


def lower_integer(total, draws, observed, level):
    if observed == 0:
        return 0
    low, high = observed - 1, total - draws + observed
    while high - low > 1:
        mid = (low + high) // 2
        if hypergeom.sf(observed - 1, total, mid, draws) > float(level):
            high = mid
        else:
            low = mid
    assert right_tail_exceeds(total, high, draws, observed, level)
    assert not right_tail_exceeds(total, high - 1, draws, observed, level)
    return high


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir", type=Path, required=True)
    parent = data(ap.parse_args().source_dir)[100000]
    total = sum(parent)
    budget = 12800
    seed = 20261129
    generator = np.random.default_rng(seed)
    all_counts = generator.multivariate_hypergeometric(parent + [100000 - total], budget)
    sample = list(map(int, all_counts[:10]))
    n = sum(sample)
    # Match 1-36*ALPHA with two marginal tails for ten retained categories.
    level = 36 * ALPHA / 20
    intervals = [(lower_integer(total,n,c,level), total - lower_integer(total,n,n-c,level)) for c in sample]
    assert all(lo <= truth <= hi for truth, (lo,hi) in zip(parent,intervals))
    l0, u0 = intervals[0]
    box = [(Fraction(lo,u0), min(Fraction(1),Fraction(hi,l0))) for lo,hi in intervals[1:]]
    solved = solve(box)
    result = {"scope":"Semi-synthetic validation conditional on the public 100,000-photon histogram.",
              "total_photons":100000,"parent_retained":total,"sampled_photons":budget,
              "sampled_retained":n,"seed":seed,"per_tail_alpha":str(level),
              "simultaneous_coverage":str(1-20*level),"gate_counts":sample,
              "parent_cell_count_intervals":intervals,
              "n_covered_in_this_draw":len(intervals),
              "parent_adjacent_logconvex_minors":[parent[j]*parent[j+2]-parent[j+1]**2 for j in range(8)],
              "positive_mixture_projection_of_ratio_outer_box":solved}
    Path(__file__).with_name("optics_hypergeom_results.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(total,n,intervals,solved["first_gate_mass_1_to_8_ns"])


if __name__ == "__main__":
    main()
