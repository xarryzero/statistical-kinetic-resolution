# Figures and plotting sources

Kaizhe Zhang and Mingkang Zhao, *Global statistical resolution of positive kinetic mixtures under correlated measurements*. Plotting package for software v1.1.0. The remote correction and design plots are inherited from the public [v1.0.0 software release](https://doi.org/10.5281/zenodo.24756587). The covariance and power figure shows the budget bound for three explicit positive diagonal baseline designs and a Gaussian limiting-power calculation at size 0.05.

|Plot|Editable renderer|Inputs|Expected vector output|
|---|---|---|---|
|1, remote correction|v1-figures/computations/plot_transition.py|correlated_cubic_results.json and analytical shear law|v1-figures/transition.pdf|
|2, covariance and power|covariance-power/render.py|fixed sampling grids, baseline precisions, covariance shear and Gaussian quantiles in script|covariance-power/covariance-power.pdf and .svg|
|3, design and singularity|v1-figures/computations/r2_plot.py|r2_condition_results.json and fixed-marginal analytical law|v1-figures/r2-budget-figure.pdf|

## Make all three figures

Use a clean Python 3.12 environment, the pinned requirements and the default Matplotlib configuration for byte comparison. Run the manifest check before regenerating outputs. The SVG in covariance-power/ supports editing. The PDF plotting files for all three figures preserve vector curves and editable source coordinates.

~~~text
python -B verify_manifest.py
python -m pip install -r requirements.txt
python -B v1-figures/computations/correlated_cubic.py
python -B v1-figures/computations/r2_condition_stress.py
python -B v1-figures/computations/plot_transition.py
python -B covariance-power/render.py
python -B v1-figures/computations/r2_plot.py
python -B covariance-power/check.py
~~~

Run python -B run_replay.py to rerun every panel renderer and its inputs in a disposable tree. The generators and vector renderers for Figures 1 and 3 come from commit 58d305791a3b6c180e0c9fa45f0d644d7d152f65. Figure 1 uses the original public PDF. Figure 2 includes CSV inputs, a vector PDF and an editable SVG in covariance-power/. The archive records environment versions, output hashes and comparison modes in evidence/figures-replay.json. The plots use synthetic designs and analytic expressions.

[Software v1.1.0](https://doi.org/10.5281/zenodo.25054755) · [Software archive across all versions](https://doi.org/10.5281/zenodo.24756586)
