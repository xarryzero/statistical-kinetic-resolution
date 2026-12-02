import PhysicalCollision
import SeparationGeometry
import GaussianExperiment
open Set MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace PhysicalDecision
open PhysicalCollision
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem convex_alternatives [MeasurableSpace E] [BorelSpace E] (I : Set ℝ) (f : ℝ → E) (hm : Measurable f)
    {L : ℝ} (bound : ∀ x ∈ I, ‖f x‖ ≤ L) (q a : ℝ) : Convex ℝ (alternatives I f q a) := by
  rintro _ ⟨μ,hμ,sμ,wμ,rfl⟩ _ ⟨ν,hν,sν,wν,rfl⟩ s t hs ht st
  letI := hμ
  letI := hν
  let S : NNReal := ⟨s,hs⟩
  let T : NNReal := ⟨t,ht⟩
  have sti : S+T=1 := NNReal.eq st
  have integ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ k ∂ρ, k ∈ I) :
      Integrable f ρ := (integrable_const L).mono' hm.aestronglyMeasurable (hρ.mono bound)
  refine ⟨S • μ + T • ν,⟨?_⟩,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure sμ _,Measure.ae_smul_measure sν _⟩,?_,?_⟩
  · rw [Measure.add_apply,Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply,measure_univ,measure_univ,mul_one,mul_one,← ENNReal.coe_add,sti]; rfl
  · rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
    change a ≤ s*μ.real {q}+t*ν.real {q}
    calc
      a = s*a+t*a := by rw [← add_mul,st,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left wμ hs) (mul_le_mul_of_nonneg_left wν ht)
  · rw [integral_add_measure ((integ μ sμ).smul_measure_nnreal (c := S))
        ((integ ν sν).smul_measure_nnreal (c := T)),integral_smul_nnreal_measure,integral_smul_nnreal_measure]
    rfl

/-- The null and a closest compactified mean determine the scalar location,
on both sides, for every physical or limiting alternative. -/
theorem separating_coordinates (C : Set E) (nonempty : C.Nonempty) (conv : Convex ℝ C)
    (m : E) (scale : ℝ) (hp : 0 < scale) (gap : 0 < Metric.infDist m C) :
    ∃ z ∈ closure C, ∃ axis : E, ‖axis‖=1 ∧ ‖z-m‖=Metric.infDist m C ∧
      let u := fun y => scale*(⟪axis,y-m⟫_ℝ-Metric.infDist m C/2)
      u m = -(scale*Metric.infDist m C/2) ∧ u z = scale*Metric.infDist m C/2 ∧
      (∀ y ∈ closure C, scale*Metric.infDist m C/2 ≤ u y) ∧
      z-m-⟪axis,z-m⟫_ℝ • axis = 0 := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex nonempty.closure
    isClosed_closure.isComplete conv.closure m
  have g : Metric.infDist m C = ‖z-m‖ := by
    rw [← Metric.infDist_closure,Metric.infDist_eq_iInf,norm_sub_rev z m,he]
    simp_rw [dist_eq_norm]
  have pos : 0 < ‖z-m‖ := g ▸ gap
  let e := (‖z-m‖)⁻¹ • (z-m)
  have normE : ‖e‖=1 := by simp [e,norm_smul,Real.norm_eq_abs,abs_of_pos pos,pos.ne']
  have ez : ⟪e,z-m⟫_ℝ = ‖z-m‖ := by
    simp [e,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,pos.ne']
  refine ⟨z,hz,e,normE,g.symm,?_,?_,?_,?_⟩
  · simp; ring
  · dsimp only; rw [ez,g]; ring
  · intro y hy
    have hv := (norm_eq_iInf_iff_real_inner_le_zero conv.closure hz).mp he y hy
    have h : 0 ≤ ⟪z-m,y-z⟫_ℝ := by rwa [← neg_sub z m,inner_neg_left,neg_nonpos] at hv
    have epos : 0 ≤ ⟪e,y-z⟫_ℝ := by rw [real_inner_smul_left]; exact mul_nonneg (inv_nonneg.mpr pos.le) h
    dsimp only
    rw [show y-m=(y-z)+(z-m) by abel,inner_add_right,ez,g]
    nlinarith [mul_nonneg hp.le epos]
  · rw [ez,smul_smul,mul_inv_cancel₀ pos.ne',one_smul,sub_self]
end PhysicalDecision
