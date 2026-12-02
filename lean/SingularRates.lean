import SingularJoint
import RateCoordinates
open MeasureTheory Set Filter Topology
namespace SingularRates
open SingularMetric SingularRecovery
noncomputable section

def E (k : ℝ) := Real.exp (-k)-1/2
def D (y : ℝ) := -Real.log (y+1/2)
def I := Ioc (-(1:ℝ)/2) (1/2)
theorem mE : Measurable E := (Real.continuous_exp.comp continuous_id.neg).measurable.sub_const _
theorem mD : Measurable D := (Real.measurable_log.comp (measurable_id.add_const _)).neg
theorem DE (k : ℝ) : D (E k)=k := by simp [D,E]
theorem ED {y : ℝ} (hy : y∈I) : E (D y)=y := by
  have hp : 0<y+1/2 := by linarith [hy.1]
  unfold E D; rw [neg_neg,Real.exp_log hp]; ring
theorem E_mem {k : ℝ} (hk : 0≤k) : E k∈I := by
  have hp := Real.exp_pos (-k)
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk)
  unfold E I; exact ⟨by linarith,by linarith⟩
theorem D_mem {y : ℝ} (hy : y∈I) : 0≤D y := by
  unfold D
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hy.1]) (by linarith [hy.2]))

def admissible (l q : ℝ) (μ : Measure ℝ) := IsProbabilityMeasure μ ∧
    (∀ᵐ k ∂μ,0≤k) ∧ l≤μ.real {q}
theorem mass (μ : Measure ℝ) (q : ℝ) : (μ.map E).real {E q}=μ.real {q} := by
  have hi : Function.Injective E := (show Function.LeftInverse D E from DE).injective
  have eq : E ⁻¹' ({E q}:Set ℝ) = {q} := Set.ext fun _ => hi.eq_iff
  simp [measureReal_def,Measure.map_apply mE (measurableSet_singleton _),eq]

theorem forward {μ : Measure ℝ} {l q : ℝ} (hm : admissible l q μ) :
    feasible l (E q) (μ.map E) := by
  obtain ⟨hi,hk,ha⟩ := hm
  letI := hi
  exact ⟨isProbabilityMeasure_map mE.aemeasurable,
    (ae_map_iff mE.aemeasurable measurableSet_Ioc).2 (hk.mono fun _ h => E_mem h),
    by simpa [mass] using ha⟩

theorem backward {ν : Measure ℝ} {l q : ℝ} (hv : feasible l (E q) ν) :
    admissible l q (ν.map D) ∧ (ν.map D).map E=ν := by
  obtain ⟨hi,hy,ha⟩ := hv
  letI := hi
  have hb : (ν.map D).map E=ν := by
    rw [Measure.map_map mE mD]
    calc _=ν.map id := Measure.map_congr (hy.mono fun _ h => ED h)
         _=ν := Measure.map_id
  exact ⟨⟨isProbabilityMeasure_map mD.aemeasurable,
    (ae_map_iff mD.aemeasurable measurableSet_Ici).2 (hy.mono fun _ h => D_mem h),
    by rwa [←mass (ν.map D) q,hb]⟩,hb⟩

def rates (l h e : ℝ) : Set ℝ := {v | ∃ μ : Measure ℝ, admissible l (D h) μ ∧
    v=rawCost e ((∫ k,Real.exp (-k) ∂μ)-1/2)
      ((∫ k,Real.exp (-(2*k)) ∂μ)-1/4) ((∫ k,Real.exp (-(3*k)) ∂μ)-1/8)}

theorem raw_integrals {μ : Measure ℝ} (hp : IsProbabilityMeasure μ) (hk : ∀ᵐ k ∂μ,0≤k)
    (e : ℝ) :
    cost e (∫ y,y ∂μ.map E) (∫ y,y^2 ∂μ.map E) (∫ y,y^3 ∂μ.map E) =
      rawCost e ((∫ k,Real.exp (-k) ∂μ)-1/2)
        ((∫ k,Real.exp (-(2*k)) ∂μ)-1/4) ((∫ k,Real.exp (-(3*k)) ∂μ)-1/8) := by
  letI := hp
  let ν := μ.map E
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map mE.aemeasurable
  have hy : ∀ᵐ y ∂ν,y∈I := (ae_map_iff mE.aemeasurable measurableSet_Ioc).2
    (hk.mono fun _ h => E_mem h)
  have ip (n : ℕ) : Integrable (fun y : ℝ => y^n) ν := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (continuous_id.pow n).aestronglyMeasurable
    filter_upwards [hy] with y hy'
    change ‖y^n‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hy'.1],by linarith [hy'.2]⟩)
  have i1 : Integrable (fun y : ℝ => y) ν := by simpa using ip 1
  have t (n : ℕ) : (∫ k,Real.exp (-((n:ℝ)*k)) ∂μ) = ∫ y,(y+1/2)^n ∂ν := by
    have hc : Continuous (fun y : ℝ => (y+1/2)^n) := by fun_prop
    rw [show ν=μ.map E from rfl,integral_map (μ:=μ) mE.aemeasurable hc.aestronglyMeasurable]
    congr 1; funext k
    simp only [E,sub_add_cancel]
    rw [←Real.exp_nat_mul]; congr 1; ring
  have t1 := t 1; have t2 := t 2; have t3 := t 3
  simp only [Nat.cast_one,one_mul,pow_one,Nat.cast_ofNat] at t1 t2 t3
  have eq2 (y : ℝ) : (y+1/2)^2=y+y^2+1/4 := by ring
  have eq3 (y : ℝ) : (y+1/2)^3=(3/4)*y+(3/2)*y^2+y^3+1/8 := by ring
  simp_rw [eq2] at t2; simp_rw [eq3] at t3
  rw [integral_add i1 (integrable_const _),integral_const] at t1
  have i12 : Integrable (fun y : ℝ => y+y^2) ν := i1.add (ip 2)
  have ia : Integrable (fun y : ℝ => (3/4)*y+(3/2)*y^2) ν := (i1.const_mul _).add ((ip 2).const_mul _)
  have ib : Integrable (fun y : ℝ => (3/4)*y+(3/2)*y^2+y^3) ν := ia.add (ip 3)
  rw [integral_add i12 (integrable_const _),integral_add i1 (ip 2),integral_const] at t2
  rw [integral_add ib (integrable_const _),
      integral_add ia (ip 3),
      integral_add (i1.const_mul _) ((ip 2).const_mul _),
      integral_const_mul,integral_const_mul,integral_const] at t3
  simp only [measureReal_univ_eq_one,one_smul] at t1 t2 t3
  rw [t1,t2,t3]
  unfold cost; change rawCost e _ _ _=rawCost e _ _ _
  congr 1 <;> dsimp [ν] <;> ring

theorem region_eq (l h e : ℝ) (hh : h∈I) : rates l h e=region l h e := by
  ext v; constructor
  · rintro ⟨μ,hm,rfl⟩
    have hy:=forward hm
    rw [ED hh] at hy
    exact ⟨μ.map E,hy,(raw_integrals hm.1 hm.2.1 e).symm⟩
  · rintro ⟨ν,hn,rfl⟩
    have hy : feasible l (E (D h)) ν := by rwa [ED hh]
    obtain ⟨hm,he⟩ := backward hy
    refine ⟨ν.map D,hm,?_⟩
    simpa only [he] using raw_integrals hm.1 hm.2.1 e

theorem raw_joint {l : ℝ} (hl : 0<l) (hl' : l<1) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ×ℝ in 𝓝 0, 0<x.2 → x.1≠0 →
    |Real.sqrt (sInf (rates l x.1 x.2))/(4*B l*x.1^2)-1| ≤ K*(|x.1|+x.2) := by
  obtain ⟨K,hK,h⟩ := SingularJoint.joint_physical hl hl'
  refine ⟨K,hK,?_⟩
  filter_upwards [h,SingularJoint.neighborhood hl hl'] with x hx hgood
  rw [region_eq _ _ _ hgood.1]; exact hx

end
end SingularRates