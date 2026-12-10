# Lean theorem map

The formal verification package compiles 181 project Lean modules with warnings as errors. The explicit source register contains 932 theorem and lemma declarations, including one Lean-private declaration. The kernel audit counts 1,776 theorem constants, including elaborator-generated auxiliaries. The collective transitive proof axioms are propext, Classical.choice and Quot.sound. The audit reports zero safe project axiom declarations. Lean 4.19.0 and the pinned mathlib libraries supply the upstream build environment.

## Seven results and their inherited verification entries

The equation labels and numbering refer to the accompanying article. Each row gives the verified hypothesis range and the corresponding kernel entries.

|Result and article label|Inputs, conclusion and extent|Lean declarations|
|---|---|---|
|1 · eq:collision-distance|Fixed grid, whitening and interior rate, positive normalized weights, pairwise distinct sites, queried fraction in a compact subinterval of (0,1). Uniform collision distance against all qualifying finite-rate laws, with a finite physical recovery sequence.|PhysicalCollision.exponentialDistance is the proposition; ClusterTheoremOne.exponentialDistance proves it. ClusterPhysicalSites.finiteWitness supplies the physical competing laws.|
|2 · eq:contact-distance|Interior vs endpoint zero counts; in one surplus dimension the better of the two endpoint directions determines the gain. The fast endpoint can be approximated with finite rates.|EndpointFace.face_count; EndpointWhitening.absolute; EndpointInverse.physical|
|3 · eq:sharp-inflation|Relative positive covariance class, Schur precision on the quotient and attainable leading budget inflation. Integer budgets require the finite separation and known common covariance.|PhysicalMetricTransport.exponential; ClusterSchurOrthogonal.inverse_principal; ConeBudget.sharp_closed_cone; GaussianObserved.raw_average; GaussianBudgetPhysical.exact; ReplicationAsymptotics.inflation|
|4 · eq:endpoint-aperture|Distinct positive times and positive diagonal baseline precisions, order-preserving confluent signs and endpoint extension. In minimum dimension all directions coincide; across finite designs the ceiling at K>1 is a supremum.|EndpointRaw.raw_tp; EndpointAperture.outward; EndpointBoundary.raw_minimal_cosine; EndpointWorstDesign.all_designs|
|5 · eq:joint-separation; eq:singular-alignment|Three-channel unit-diagonal covariance path. Fixed fraction and both signs of displacement; uniform relative speed of the two degenerations. The shorter raw-coordinate proof uses the same feasible physical witness.|SingularFixed.raw_fixed; SingularBudget.sharp_inflation; SingularRecovery.witness_ok; SingularRates.raw_joint; RoundFiveAlignment.witness_in_plane; RoundFiveAlignment.limiting_raw; RoundFiveAlignment.limiting_dual_alignment|
|6 · eq:kernel-distance|Fixed finite-dimensional norm, a physical local chart, independent Taylor jets, compatible compactification, positive global witness. Remainder H plus the modulus of the top derivative. A maximizing dual contrast can be nonunique.|KernelDistance.chart; ClusterBanachDual.formula; ClusterKernelInverse.chart; ReviewEndpoint.translated_reference|
|7 · eq:stieltjes-corner; eq:endpoint-penalty|Fixed positive time design; inverse Gram extremum, sufficient physical support criterion, compactified deficit and uniqueness. The paper uses the time-normalized denominator with leading coefficient ∏tⱼ.|StieltjesDesign.time_max; StieltjesPerturbSupport.uniform_threshold; StieltjesAxis.added_point_max; ReviewEndpoint.penalty|

## Scope of the new modules

| Module | Selected kernel entries | Scope |
|---|---|---|
| Round7Interfaces | exact_lower_moment_recovery | Equality-constrained lower-moment recovery for the finite local construction. |
| Round7Interfaces | companion_interval_iff | The signed polynomial forms locate the distinct positively weighted companion nodes on a closed interval. |
| Round7Contact | interval_from_tilted_quadrature | The interval test applies to an exact tilted quadrature after removal of the query atom. The query must itself be in the interval for the whole law to have that support. |
| Round7Contact | switch_branch_slope | The derivative is 1+7β for a differentiable branch satisfying the verified equations and initial conditions. Branch existence and the side with positive mass use separate analytic arguments. |
| Round7SharpAnchor | exact_reserved_recovery | Uniform positive finite quadrature with the exact query mass after reserving a specified remote fraction, exact lower moments and controlled top moment. |
| Round7SharpAnchor | exact_quadrature_reading | A scalar reading estimate for any of the admissible quadratures, with the same prescribed moments and controlled top coefficient. |

The selected entries retain the hypotheses in their elaborated types. Consult verification/v1.1.0/lean/evidence/kernel-entry-types-and-axioms.txt for those types and their individual proof-axiom sets. The declarations and links in verification/v1.1.0/lean/evidence/declaration-graph.json and verification/v1.1.0/lean/evidence/entry-transitive-closure.json refer to project constants in types and proof bodies. See verification/v1.1.0/lean/evidence/named-source-statements.json for the explicit source register and verification/v1.1.0/lean/evidence/kernel-audit.log for kernel-root records. The inherited scope is described in the [v1.0.0 theorem map](https://github.com/xarryzero/statistical-kinetic-resolution/blob/v1.0.0/THEOREM_LEAN_MAP.md).
