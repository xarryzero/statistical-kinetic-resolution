# Global statistical resolution of positive kinetic mixtures under correlated measurements

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24756333.svg)](https://doi.org/10.5281/zenodo.24756333) [![Software v1.0.0 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24756587.svg)](https://doi.org/10.5281/zenodo.24756587)

**Research software · version 1.0.0**

Kaizhe Zhang, School of Energy and Environment, City University of Hong Kong, Hong Kong SAR, China ([ORCID](https://orcid.org/0009-0007-5676-122X)). Mingkang Zhao, School of Physics and Astronomy, Sun Yat-sen University, China ([ORCID](https://orcid.org/0009-0003-4485-8092)).

For a fixed reference kinetic mixture, we ask how many independent measurement vectors distinguish it from any mixture carrying a prescribed mass at a specified nearby rate. The full within-vector covariance affects the answer. The earlier paper bounds hidden mass for deterministic measurement bands. The present work gives a uniform physical separation law, quantifies how remote rates change the correlated Gaussian budget and treats arbitrary exponential grids, general observation kernels and finite-error Stieltjes channels. The alternating-corner and inverse-Gram constructions have antecedents in the earlier paper. [Earlier paper](https://arxiv.org/abs/2611.36950)

|Result|Mathematical content|Principal Lean proof|
|---|---|---|
|1|Sharp distance uniformly over shrinking gaps and positive weights; finite physical recovery|ClusterTheoremOne.exponentialDistance; ClusterPhysicalSites.finiteWitness|
|2|Contact count and two endpoint rays in one surplus dimension|EndpointFace.face_count; EndpointWhitening.absolute|
|3|Sharp condition-limited replication inflation with an attaining metric|ConeBudget.sharp_closed_cone; PhysicalMetricTransport.exponential|
|4|Endpoint aperture for arbitrary distinct positive times and the all-design supremum|EndpointRaw.raw_tp; EndpointBoundary.raw_minimal_cosine; EndpointWorstDesign.all_designs|
|5|Divergent loss even with fixed marginal variances; joint physical limit|SingularFixed.raw_fixed; SingularRates.raw_joint; RoundFiveAlignment.witness_in_plane|
|6|Sharp law for a compatible smooth physical observation chart in a fixed finite-dimensional norm|KernelDistance.chart; ClusterBanachDual.formula|
|7|Exact Stieltjes error-box bound, correction, finite-support tests and endpoint normalization|StieltjesDesign.time_max; StieltjesPerturbSupport.uniform_threshold; StieltjesAxis.added_point_max; ReviewEndpoint.penalty|

At size 0.05 and target power 0.80, one two-time experiment with correlation 0.70 requires **106 independent full vectors** at its finite distance. The leading asymptotic value gives 37 on substitution. In a separate three-channel shear example the global leading distance is 1/√5 times the local one; the local design gives limiting worst power 0.297062. Public fluorescence and TD–NMR records inform separate, descriptive calculations.

## Reproduce the calculations

1. Install Python 3.12 and the packages in `requirements.txt` (the original run used 3.12.14). All Python commands assume assertions enabled. Run from the extracted archive root.
2. Run `python tools/fetch_inputs.py DATA_DIRECTORY` to retrieve the two pinned MATLAB files and NMR workbook. Existing files with the expected hashes are reused. See `THIRD-PARTY-NOTICES.md` for attribution, versions and permissions.
3. Run `python reviews/round5/verification/numerical_replay.py --kaye DATA_DIRECTORY --nmr DATA_DIRECTORY/validationData.xlsx --evidence RESULTS`. Per-output checksums, exact rational brackets, joint/cubic/Stieltjes benchmarks, numerical comparisons and covariance calculations are saved to RESULTS. Plot metadata and floating-point diagnostics depend on the pinned environment. Small stored digests allow verification of outputs derived from the third-party fluorescent histograms.
4. Obtain Lean 4.19.0 and a clean mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b` with its matching upstream libraries built or cached. Run `python reviews/round5/verification/lean_rebuild.py --lean LEAN --mathlib MATHLIB --objects EMPTY_DIR --evidence RESULTS`, followed by `python reviews/round5/verification/final_kernel.py --lean LEAN --mathlib MATHLIB --objects EMPTY_DIR --evidence RESULTS`. The object directory must be empty at the start of the first command. The 176 core sources have 1,742 kernel theorem constants. Including the two supplementary proof modules gives 178 modules and 1,754 kernel theorem constants, including generated equations. The joint transitive proof dependencies are propext, Classical.choice and Quot.sound.
5. `THEOREM_LEAN_MAP.md` gives assumptions and formalization scope. The full moving switch curve, continuous sampling design, chi-square calibration and full Poisson likelihood bridge use analytic arguments in the paper. The core Lake package version is its historical build-system identifier; the archive and citation version is 1.0.0.

All paths under `reviews/` in this software archive are standalone verification code or numerical benchmarks. See `RELEASE-NOTES.md`, `CHANGELOG.md`, `LICENSE` and `THIRD-PARTY-NOTICES.md`. The archive manifest records the SHA-256 of each included file except the manifest itself. The new project code is licensed under MIT. Third-party content and upstream dependencies retain their original terms.

## Citation and related records

The article bibliography is reproduced in `REFERENCES.tex`. Use the author order and version in `CITATION.cff`; Zenodo reads `.zenodo.json`. The earlier public DOI identifies the predecessor. This release and its associated paper have their own identifiers.

- [Software repository](https://github.com/xarryzero/statistical-kinetic-resolution)
- [Software version DOI](https://doi.org/10.5281/zenodo.24756587)
- [All software versions](https://doi.org/10.5281/zenodo.24756586)
- [Zenodo preprint DOI](https://doi.org/10.5281/zenodo.24756333)

