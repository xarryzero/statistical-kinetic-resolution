"""Independent checks for the kinetic-resolution manuscript. Python 3.12, standard library."""
from fractions import Fraction as F
from math import ceil, comb, exp, factorial, isclose, log, prod, sqrt
from statistics import NormalDist


def dot(left, right):
    return sum(x*y for x, y in zip(left, right, strict=True))


def endpoint_check():
    """Verify ratio-of-leading-coefficients, scaling, and a corner counterexample."""
    times = (F(1), F(2))
    z, y = F(2), F(1, 2)
    corner = (F(31, 63), F(12, 35))
    rates = (z, F(51, 100))
    mass = (F(227, 447), F(15251, 31290), F(1, 210))
    assert sum(mass) == 1
    for t, reading in zip(times, corner, strict=True):
        assert sum(w/(1+t*k) for w, k in zip(mass[:2], rates, strict=True)) == reading
    optimal_value = F(11, 21)
    endpoint = prod(1+t*z for t in times) / (prod(times)*(z-y)**2)
    correct_slack = optimal_value - mass[0] - mass[2]*endpoint
    omitted_slack = optimal_value - mass[0] - mass[2]*endpoint*prod(times)
    assert (endpoint, correct_slack, omitted_slack) == (F(10, 3), F(1, 9387), F(-148, 9387))

    times = (F(2, 3), F(5, 7), F(11, 9), F(3, 2))
    roots = (F(4, 7), F(8, 5))
    z = F(17, 9)
    scale, shift, q_scale = F(11, 6), F(3, 11), F(13, 7)
    denominator_constants = tuple(1-t*shift/scale for t in times)
    scaled_times = tuple(t/scale for t in times)
    scaled_roots = tuple(scale*k+shift for k in roots)
    scaled_z = scale*z+shift
    d_at_z = prod(1+t*z for t in times)
    q_at_z = prod(z-k for k in roots)
    d_at_scaled_z = prod(a+b*scaled_z for a, b in zip(denominator_constants, scaled_times, strict=True))
    q_at_scaled_z = q_scale*prod(scaled_z-k for k in scaled_roots)
    penalty = d_at_z / (prod(times)*q_at_z**2)
    scaled_penalty = d_at_scaled_z*q_scale**2 / (prod(scaled_times)*q_at_scaled_z**2)
    assert penalty == scaled_penalty
    assert d_at_z == d_at_scaled_z
    assert q_at_scaled_z == q_scale*scale**len(roots)*q_at_z
    print(f"Stieltjes: endpoint={endpoint}; slacks={correct_slack}/{omitted_slack}; irregular affine invariance=exact")


def chart_and_jet_check():
    """Verify the physical response and the leading Taylor tensor in two coordinates."""
    reference = F(3, 2)
    offsets = (F(-1, 4), F(1, 3))
    weights = (F(2, 7), F(5, 7))
    mean = tuple(sum(w/(1+t*(reference+x)) for w, x in zip(weights, offsets, strict=True)) for t in (1, 2))
    assert mean == (F(58, 153), F(23, 98))
    assert mean != tuple(sum(w/(1+t*x) for w, x in zip(weights, offsets, strict=True)) for t in (1, 2))

    times = (1, 2, 3, 4)
    x_star, order = F(1, 2), 4
    def physical_jet(m):
        return tuple(x_star**t * F((-t)**m, factorial(m)) for t in times)

    def survival_jet(j):
        return tuple(comb(t, j)*x_star**(t-j) for t in times)

    displacement = [F(0)] + [x_star*F((-1)**m, factorial(m)) for m in range(1, order+1)]
    powers = [[F(1)] + [F(0)]*order]
    for j in range(1, order+1):
        previous = powers[j-1]
        powers.append([sum(previous[l]*displacement[k-l] for l in range(k+1))
                       for k in range(order+1)])
    for m in range(1, order+1):
        reconstructed = [F(0)]*len(times)
        for j in range(1, m+1):
            reconstructed = [u+powers[j][m]*v
                             for u, v in zip(reconstructed, survival_jet(j), strict=True)]
        assert tuple(reconstructed) == physical_jet(m)
    normal = (-1, 3, -4, 2)
    for j in range(1, 4):
        assert dot(normal, survival_jet(j)) == 0
    assert dot(normal, physical_jet(4)) == x_star**4*dot(normal, survival_jet(4))

    def scale_and_mass(sites, weights, query):
        cardinal = tuple(prod((query-y)/(x-y) for y in sites if y != x) for x in sites)
        mass = 1/sum(l*l/w for l, w in zip(cardinal, weights, strict=True))
        return prod((query-x)**2 for x in sites)*mass, mass

    def map_offset(x):
        return -2*x+x*x

    previous_error = None
    for denominator in (16, 64, 256, 1024):
        h = F(1, denominator)
        sites = (-h, h**2, h**2+h**3)
        query = sites[-1]+h**7
        weights = (h**9, h**3, 1-h**9-h**3)
        original, old_mass = scale_and_mass(sites, weights, query)
        changed, changed_mass = scale_and_mass(tuple(map(map_offset, sites)), weights, map_offset(query))
        error = abs(changed/(2**6*original)-1)
        assert error < 4*h
        assert abs(changed_mass/old_mass-1) < 4*h
        if previous_error is not None:
            assert error < previous_error
        previous_error = error
    print(f"Theorem 6 physical reference={mean}; exponential Taylor chain and factorials=exact; nested gap chart error/h={float(previous_error/h):.3g}")


def covariance_check():
    """Check relative precision, quotient precision and the squared leading budget."""
    # S0=diag(4,9) and Sigma=[[8,3],[3,9]], with L equal to the second axis.
    scale1, scale2 = F(2), F(3)
    s11, s12, s22 = F(8), F(3), F(9)
    det = s11*s22-s12*s12
    w11 = scale1**2*s22/det
    w12 = -scale1*scale2*s12/det
    w22 = scale2**2*s11/det
    quotient = w11-w12*w12/w22
    assert quotient == scale1**2/s11 == F(1, 2)
    u = F(7, 3)
    optimum = -w12*u/w22
    at_optimum = w11*u*u+2*w12*u*optimum+w22*optimum*optimum
    assert at_optimum == quotient*u*u
    for d in (F(1, 7), F(-5, 3), F(0)):
        v = optimum+d
        assert w11*u*u+2*w12*u*v+w22*v*v == at_optimum+w22*d*d

    # Unconstrained orthogonal ray and K=4 have the explicitly extremal metric.
    k = F(4)
    d, b = (k+1)/2, (1-k)/2
    cone_minimum_sq = d-b*b/d
    assert d/cone_minimum_sq == (k+1)**2/(4*k) == F(25, 16)
    print(f"Relative Schur covariance identity={quotient}; worst squared-distance ratio at c=0,K=4={d/cone_minimum_sq}")


def two_reading_budget():
    """Use a certified-sign tangency for the continuum two-reading problem."""
    h = 0.35
    forced = exp(-log(2)-h)
    v1, v2, cov = 0.1**2, 0.09**2, 0.7*0.1*0.09
    det = v1*v2-cov**2

    def point(a):
        residual = ((forced+a)/2-0.5, (forced*forced+a*a)/2-0.25)
        g = ((v2*residual[0]-cov*residual[1])/det,
             (v1*residual[1]-cov*residual[0])/det)
        return g[0]+2*a*g[1], g, residual

    lo, hi = 0.5, 0.8
    assert point(lo)[0] < 0 < point(hi)[0]
    for _ in range(50):
        a = (lo+hi)/2
        if point(a)[0] < 0:
            lo = a
        else:
            hi = a
    a = (lo+hi)/2
    derivative, g, residual = point(a)
    assert g[1] > 0 and abs(derivative) < 1e-12
    # The derivative is zero at the exact root. The remaining term g[1]*(s-a)^2
    # is nonnegative for every point of the continuous survival graph.
    finite = sqrt(dot(g, residual))
    contrast = (F(-4), F(4))
    assert dot(contrast, (F(-1, 2), F(-1, 2))) == 0
    assert dot(contrast, (F(1, 4), F(1, 2))) == 1
    variance = dot(contrast, (v1*contrast[0]+cov*contrast[1], cov*contrast[0]+v2*contrast[1]))
    leading = h*h/sqrt(variance)
    unit_normal = NormalDist()
    q = unit_normal.inv_cdf(0.95)+unit_normal.inv_cdf(0.8)
    finite_budget, leading_budget = (ceil((q/distance)**2) for distance in (finite, leading))
    assert (finite_budget, leading_budget) == (106, 37)
    assert isclose(finite, 0.241898, abs_tol=1e-6)
    assert isclose(leading, 0.41295, abs_tol=1e-5)
    print(f"Gaussian: finite distance={finite:.10f}, leading distance={leading:.10f}; vector repetitions={finite_budget}/{leading_budget}")


if __name__ == "__main__":
    endpoint_check()
    chart_and_jet_check()
    covariance_check()
    two_reading_budget()

