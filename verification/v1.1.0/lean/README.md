# Lean verification · v1.1.0

Global statistical resolution of positive kinetic mixtures under correlated measurements

Kaizhe Zhang and Mingkang Zhao

This package includes all 178 inherited v1.0.0 modules and three new modules, along with pinned dependency specifications, a verification driver and archived evidence. The previous sources retain their original bytes. See THEOREM_LEAN_MAP.md for the new interfaces and evidence.

## Rebuild from a source checkout

Use Python 3.9 or later, Git, Lean 4.19.0 (6caaee842e94) and mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. To provision the pinned Lake checkout, run lake exe cache get from the repository's lean directory under an elan installation. From the repository root, run:

    python verification/v1.1.0/lean/verify.py --repository . --lean /path/to/lean --mathlib /path/to/mathlib --output /path/to/new-audit

For sibling dependency checkouts, pass --packages /path/to/lean/.lake/packages alongside --mathlib /path/to/lean/.lake/packages/mathlib. Windows users can pass the full path to lean.exe. The standalone [Lean ZIP](https://github.com/xarryzero/statistical-kinetic-resolution/releases/tag/v1.1.0) includes its own manifest and a flat source layout.

## Read the evidence

The 181 rows in evidence/compilation.tsv identify the fresh compilations and source hashes. The execution summary and kernel evidence record 932 explicit theorem or lemma statements, including one Lean-private declaration, and 1,776 kernel theorem constants, including generated auxiliaries. The collective proof-axiom union is propext, Classical.choice and Quot.sound, with zero safe project axiom declarations. The audit lists compiler-generated implementation declarations separately. The archived project build used pinned upstream objects.

- [Software v1.1.0](https://doi.org/10.5281/zenodo.25054755) · [Software archive across all versions](https://doi.org/10.5281/zenodo.24756586)
- [Version 1.0.0 software](https://doi.org/10.5281/zenodo.24756587)
- [Preprint](https://arxiv.org/abs/2612.04465v2)
