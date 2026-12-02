import CubicRates
import Mathlib.MeasureTheory.Function.L2Space

open Set MeasureTheory Filter Metric
open scoped InnerProductSpace ENNReal
noncomputable section
namespace CubicIdent

theorem ident {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l s : ℝ} (hm : ∀ᵐy ∂μ, y=l ∨ y=s) (hn : ∀ᵐy ∂ν,y=l ∨ y=s)
    (eqm : (∫y,y ∂μ)=∫y,y ∂ν) : μ=ν := by
  classical
  ext A hA
  let F := A.indicator (fun _ => (1:ℝ))
  let b := (F l-F s)/(l-s)
  have vl : F s + b*(l-s)=F l := by
    by_cases ls : l=s
    · simp [ls]
    · dsimp [b];rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ls)];ring
  have eval (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (sp : ∀ᵐy ∂ρ,y=l ∨ y=s) :
      ρ.real A = F s+b*(∫y,y ∂ρ)-b*s := by
    have it : Integrable (fun y : ℝ=>y) ρ := (integrable_const (|l|+|s|)).mono'
      measurable_id.aestronglyMeasurable (sp.mono (fun y hy=>by rcases hy with rfl|rfl <;> simp [Real.norm_eq_abs]))
    have eqv : F=ᵐ[ρ] fun y=>F s+b*y-b*s := by
      filter_upwards [sp] with y hy
      rcases hy with rfl|rfl
      · linarith only [vl]
      · ring
    have fA : (∫y,F y ∂ρ)=ρ.real A := by simp [F,integral_indicator_const _ hA]
    have leftI : Integrable (fun y : ℝ=>F s+b*y) ρ := (integrable_const (F s)).add (it.const_mul b)
    rw [←fA,integral_congr_ae eqv,
      integral_sub leftI (integrable_const (b*s)),
      integral_add (integrable_const (F s)) (it.const_mul b),integral_const_mul]
    simp
  apply (measureReal_eq_measureReal_iff).mp
  rw [eval μ hm,eval ν hn,eqm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem integrable_on {f : ℝ→E} {L U : ℝ} (ct : Continuous f)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐy ∂μ,y∈Icc L U) : Integrable f μ := by
  obtain ⟨C,cb⟩ := isCompact_Icc.exists_bound_of_continuousOn ct.continuousOn (s:=Icc L U)
  exact (integrable_const C).mono' ct.aestronglyMeasurable (hs.mono cb)

theorem residual {T : ℝ→E} (ct : Continuous T) {lam h L U : ℝ}
    (lp : 0<lam) (la : lam<1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐy ∂μ,y∈Icc L U) (mass : lam≤μ.real {h}) :
    ∃ν : Measure ℝ,IsProbabilityMeasure ν ∧ (∀ᵐy ∂ν,y∈Icc L U) ∧
      μ=ENNReal.ofReal lam • Measure.dirac h+ENNReal.ofReal (1-lam) • ν ∧
      (∫y,T y ∂μ)=∫y,CubicFinite.mix T lam h y ∂ν := by
  obtain ⟨ν,prob,ac,de⟩ := CubicLaw.peel lp la mass
  letI := prob
  have sv := ac.ae_le hs
  have it := integrable_on ct ν sv
  have si : Integrable (fun y=>(1-lam) • T y) ν := it.smul (1-lam)
  refine ⟨ν,prob,sv,de,?_⟩
  rw [de,integral_add_measure (integrable_dirac.smul_measure (by simp)) (it.smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal lp.le,
    ENNReal.toReal_ofReal (sub_pos.mpr la).le]
  unfold CubicFinite.mix
  rw [integral_add (integrable_const (lam • T h)) si,integral_const,integral_smul]
  simp

theorem exposed {R : ℝ→E} (ct : Continuous R) {L U : ℝ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (su : ∀ᵐy ∂μ,y∈Icc L U)
    {z : E} (eqm : (∫y,R y ∂μ)=z) (vari : ∀y∈Icc L U,⟪z,z⟫_ℝ≤⟪z,R y⟫_ℝ) :
    ∀ᵐy ∂μ,⟪z,R y⟫_ℝ=⟪z,z⟫_ℝ := by
  have it := integrable_on ct μ su
  have ix : Integrable (fun y=>⟪z,R y⟫_ℝ) μ := (innerSL ℝ z).integrable_comp it
  have iz : (∫y,⟪z,R y⟫_ℝ ∂μ)=⟪z,z⟫_ℝ := by rw [integral_inner it,eqm]
  have zero := (integral_eq_zero_iff_of_nonneg_ae (su.mono (fun x hx=>sub_nonneg.mpr (vari x hx)))
    (ix.sub (integrable_const _))).mp (by
      change (∫y,⟪z,R y⟫_ℝ-⟪z,z⟫_ℝ ∂μ)=0
      rw [integral_sub ix (integrable_const ⟪z,z⟫_ℝ),iz];simp)
  exact zero.mono (fun _ e=>sub_eq_zero.mp e)

end CubicIdent
#print axioms CubicIdent.ident
#print axioms CubicIdent.exposed


