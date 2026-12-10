# Global statistical resolution of positive kinetic mixtures under correlated measurements

**Research software · version 1.1.0**

Kaizhe Zhang, School of Energy and Environment, City University of Hong Kong, Hong Kong SAR, China ([ORCID](https://orcid.org/0009-0007-5676-122X)). Mingkang Zhao, School of Physics and Astronomy, Sun Yat-sen University, China ([ORCID](https://orcid.org/0009-0003-4485-8092)).

The software studies statistical separation for positive kinetic mixtures measured with correlated errors. It includes formal proofs, exact and numerical certificates, and reproducible figures. Version 1.1.0 adds three Lean modules for constrained moment recovery, contact and support tests, and a uniform quadrature and reading estimate. It also includes new numerical checks and a two-panel covariance and power figure.

This release accompanies the manuscript submitted to *Inverse Problems*. Start with the [complete Lean 4 download](https://github.com/xarryzero/statistical-kinetic-resolution/releases/download/v1.1.0/statistical-kinetic-resolution-v1.1.0-lean-verification.zip), the [seven-result theorem map](THEOREM_LEAN_MAP.md), or the [arbitrary-size collision theorem](lean/ClusterTheoremOne.lean). The [exact reserved-mass construction](lean/Round7SharpAnchor.lean) supplies the new quadrature and scalar reading estimate.

## Verification and reproduction

- **Lean.** The audited project contains 181 Lean files, 932 explicit theorem or lemma declarations and 1,776 kernel theorem constants, including generated auxiliaries. The frozen evidence records Lean 4.19.0, pinned mathlib objects and the transitive proof axioms propext, Classical.choice and Quot.sound. See [the theorem map](THEOREM_LEAN_MAP.md) and [verification instructions](verification/v1.1.0/lean/README.md).
- **Numerical results.** The [reproduction package](verification/v1.1.0/numerical/README.md) includes collision stress tests, Stieltjes endpoint tests and exact covariance and power checks. The public input fetcher checks the hash of each pinned empirical input. See [third-party notices](THIRD-PARTY-NOTICES.md).
- **Figures.** The [plotting package](verification/v1.1.0/figures/README.md) includes vector PDFs, editable sources and the data for every plot. The plotting examples use analytic expressions and synthetic designs.

Download the three ZIPs and the SHA-256 manifest from the [v1.1.0 release](https://github.com/xarryzero/statistical-kinetic-resolution/releases/tag/v1.1.0). The Lean ZIP includes a portable layout for building the complete corpus. See [release notes](RELEASE-NOTES.md), [changelog](CHANGELOG.md) and [license](LICENSE).

## Citation and related records

Use the author order and version in [CITATION.cff](CITATION.cff). The bibliography is available in [REFERENCES.tex](REFERENCES.tex).

- [Software repository](https://github.com/xarryzero/statistical-kinetic-resolution)
- [Software version DOI](https://doi.org/10.5281/zenodo.25054755)
- [All software versions](https://doi.org/10.5281/zenodo.24756586)
- [Zenodo preprint DOI](https://doi.org/10.5281/zenodo.24756333)
- [arXiv preprint](https://arxiv.org/abs/2612.04465v2)

- [Version 1.0.0 software](https://doi.org/10.5281/zenodo.24756587)
