# Lean theorem map

The formal verification package compiles 181 project Lean modules with warnings as errors. The explicit source register contains 932 theorem and lemma declarations, including one Lean-private declaration. The kernel audit counts 1,776 theorem constants, including elaborator-generated auxiliaries. The collective transitive proof axioms are propext, Classical.choice and Quot.sound. The audit reports zero safe project axiom declarations. Lean 4.19.0 and the pinned mathlib libraries supply the upstream build environment.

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
