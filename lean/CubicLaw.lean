import CubicFinite
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set MeasureTheory Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace CubicLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def means (T : ℝ→E) (I : Set ℝ) (h lam : ℝ) : Set E :=
  {x | ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐy ∂μ,y∈I) ∧ lam≤μ.real {h} ∧ x=∫y,T y ∂μ}

theorem peel {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam h : ℝ}
    (lp : 0<lam) (la : lam<1) (mass : lam≤μ.real {h}) :
    ∃ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν≪μ ∧
      μ = ENNReal.ofReal lam • Measure.dirac h + ENNReal.ofReal (1-lam) • ν := by
  let q : ℝ≥0 := ⟨lam,lp.le⟩
  let t : ℝ≥0 := ⟨1-lam,(sub_pos.mpr la).le⟩
  have tn : t≠0 := NNReal.coe_ne_zero.mp (sub_pos.mpr la).ne'
  let δ := q • Measure.dirac h
  have dq : δ≤μ := by
    apply Measure.le_iff.mpr
    intro B mb
    by_cases inB : h∈B
    · have d1 : (q:ℝ≥0∞)≤μ {h} := (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).mp mass
      rw [show δ B=(q:ℝ≥0∞)*Measure.dirac h B by rfl,Measure.dirac_apply_of_mem inB,mul_one]
      exact
        d1.trans (measure_mono (singleton_subset_iff.mpr inB))
    · simp [δ,Measure.coe_nnreal_smul_apply,Measure.dirac_apply' _ mb,inB]
  let η := μ-δ
  let ν := t⁻¹ • η
  have mη : η univ=(t:ℝ≥0∞) := by
    rw [show η univ=(μ-δ) univ by rfl, Measure.sub_apply MeasurableSet.univ dq]
    simp only [δ,measure_univ,Measure.coe_nnreal_smul_apply,mul_one]
    rw [←ENNReal.coe_one,←ENNReal.coe_sub]
    exact congrArg (fun x : ℝ≥0=>(x:ℝ≥0∞)) (NNReal.eq (by rw [NNReal.coe_sub (show q≤1 from by exact la.le)];rfl))
  have prob : IsProbabilityMeasure ν := by
    constructor
    change ((t⁻¹:ℝ≥0):ℝ≥0∞)*η univ=1
    rw [mη,←ENNReal.coe_mul,inv_mul_cancel₀ tn]
    rfl
  refine ⟨ν,prob,?_,?_⟩
  · have hη : η≤μ := Measure.sub_le
    exact (Measure.smul_absolutelyContinuous (c:=((t⁻¹:ℝ≥0):ℝ≥0∞))).trans (Measure.absolutelyContinuous_of_le hη)
  · have eq1 : ENNReal.ofReal lam=(q:ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal q
    have eq2 : ENNReal.ofReal (1-lam)=(t:ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal t
    rw [eq1,eq2]
    change μ=δ+t • ν
    rw [show t • ν=η by simp [ν,smul_smul,tn],add_comm]
    exact (Measure.sub_add_cancel_of_le dq).symm

theorem memHull {T : ℝ→E} (ct : Continuous T) {lam h L U : ℝ}
    (lp : 0<lam) (la : lam<1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (supp : ∀ᵐy ∂μ,y∈Icc L U) (mass : lam≤μ.real {h}) :
    (∫y,T y ∂μ)∈CubicFinite.dataHull T lam h L U := by
  obtain ⟨ν,pν,ac,de⟩ := peel lp la mass
  letI := pν
  have sν : ∀ᵐy ∂ν,y∈Icc L U := ac.ae_le supp
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ct.continuousOn (s:=Icc L U)
  have it : Integrable T ν := (integrable_const C).mono' ct.aestronglyMeasurable (sν.mono hC)
  let F := CubicFinite.mix T lam h
  have fc : Continuous F := continuous_const.add (ct.const_smul _)
  have fi : Integrable F ν := (integrable_const _).add (it.smul _)
  have z := (convex_convexHull ℝ (F '' Icc L U)).integral_mem
    (CompactEscape.compact_hull (isCompact_Icc.image fc)).isClosed
    (sν.mono (fun y hy=>subset_convexHull ℝ _ ⟨y,hy,rfl⟩)) fi
  have eqm : (∫y,T y ∂μ)=(∫y,F y ∂ν) := by
    rw [de,integral_add_measure (integrable_dirac.smul_measure (by simp))
      (it.smul_measure (by simp)),integral_smul_measure,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal lp.le, ENNReal.toReal_ofReal (sub_pos.mpr la).le]
    unfold F CubicFinite.mix
    have si : Integrable (fun y=>(1-lam) • T y) ν := it.smul (1-lam)
    rw [integral_add (integrable_const (lam • T h)) si,integral_const,integral_smul]
    simp
  rwa [eqm]

end CubicLaw
#print axioms CubicLaw.peel
#print axioms CubicLaw.memHull



