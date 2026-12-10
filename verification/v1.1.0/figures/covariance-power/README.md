# Covariance geometry and power

The article plots two analytical comparisons. Run the following from this folder. Python 3.12 with NumPy 2.3.5, Matplotlib 3.11.2 and SymPy 1.14.0 was used for the archived output.

~~~text
python render.py
python check.py
~~~

Each member of the first panel has r=1, rate centre 1, times t=(1/b,1,b) and diagonal reference precisions p_i exp(2t_i)/t_i², where p=(1/b,1−2/b,1/b). The shape of the actual covariance varies up to the stated relative condition cap. The two projected endpoint cosines and their minimum are in fixed-designs.csv. The design-specific optima and across-design supremum are in covariance-budget.csv.

For the distinct three-reading experiment in the second panel the centre is log(2), times are (1,2,3), and the raw precision is W₄ᵀW₄ for the shear map given in the paper. Each independent full-vector Gaussian observation has a common known covariance. The test size is 0.05 and the local target power 0.80. The integer budget divided by the continuous leading local budget has limiting ratio s. At s>0 the predicted and actual limiting powers are Φ(√(s/B)(z_.95+z_.80)−z_.95) for B=1 and B=5; the plotted intercept s=0 is the limiting size. Values are in gaussian-power.csv.

The test script reconstructs the extremal metric, checks positivity of exact mixed Gram minors and constructs rational two-sided brackets for the singular family. covariance-checks.json contains exact squared endpoints. The SVG and PDF are vector outputs.

