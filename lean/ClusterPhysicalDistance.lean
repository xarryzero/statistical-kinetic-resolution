import ClusterRateBasis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact equality between the literal absolute-rate Bochner-mean problem and
the local all-probability-law infimum, followed by the source theorem. -/
open Set Finset Metric Filter MeasureTheory ClusterCardinal ClusterRateBasis
open scoped BigOperators
noncomputable section
namespace ClusterPhysicalDistance

def shift (d : ℝ) (μ : Measure ℝ) := μ.map (fun x=>d+x)

theorem measurableShift (d : ℝ) : Measurable (fun x : ℝ=>d+x) := measurable_const.add measurable_id

theorem shiftProb (d : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (shift d μ) := isProbabilityMeasure_map
      (measurable_const.add measurable_id).aemeasurable

theorem shiftSupport (d l : ℝ) (μ : Measure ℝ) (hs : ∀ᵐ x ∂μ,l≤x) :
    ∀ᵐ x ∂shift d μ,d+l≤x :=
  (ae_map_iff (measurable_const.add measurable_id).aemeasurable measurableSet_Ici).2
    (hs.mono (fun _ hx=>add_le_add_left hx _))

theorem shiftAtom (d z : ℝ) (μ : Measure ℝ) : (shift d μ).real {d+z}= μ.real {z} := by
  simp only [shift,measureReal_def,Measure.map_apply (measurableShift d)
    (measurableSet_singleton _)]
  rw [show (fun x : ℝ=>d+x) ⁻¹' ({d+z}:Set ℝ)={z} by ext y; exact add_left_cancel_iff]

theorem shiftInv (c : ℝ) (μ : Measure ℝ) : shift c (shift (-c) μ)=μ := by
  unfold shift
  rw [Measure.map_map (measurableShift c) (measurableShift (-c))]
  simpa only [Function.comp_def,add_neg_cancel_left] using μ.map_id

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem measuredMean {n : ℕ} (t : Fin n→ℝ) (tp : ∀i,0<t i) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ,-c≤y) :
    (∫k,PhysicalCollision.expDesign t W.toContinuousLinearMap k ∂shift c μ) =
    offset t c W (fun i=>∫y,Real.exp (-t i*y) ∂μ) := by
  let v := fun y : ℝ=>fun i=>Real.exp (-t i*y)
  have cont : Continuous v := continuous_pi (fun i=>Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have raw : Integrable v μ := by
    apply Integrable.mono' (integrable_const (μ:=μ) ‖v (-c)‖) cont.aestronglyMeasurable
    filter_upwards [hs] with y hy
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (show ‖v y i‖≤‖v (-c) i‖ by
      simp only [v,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr (tp i).le)).trans (norm_le_pi_norm _ i)
  have cc : Continuous (PhysicalCollision.expDesign t W.toContinuousLinearMap) := W.continuous.comp cont
  rw [shift,integral_map (measurableShift c).aemeasurable cc.aestronglyMeasurable]
  simp_rw [atOffset]
  rw [(offset t c W).integral_comp_comm]
  congr 1
  funext i
  exact ((ContinuousLinearMap.proj i : (Fin n→ℝ)→L[ℝ] ℝ).integral_comp_comm raw).symm

omit [FiniteDimensional ℝ E] in
theorem reference {n r : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (x w : Fin r→ℝ) :
    ∑i,w i • PhysicalCollision.expDesign t W.toContinuousLinearMap (c+x i) =
    offset t c W (fun k=>ClusterReadings.lawEval w x (fun y=>Real.exp (-t k*y))) := by
  simp_rw [atOffset,←map_smul,←map_sum]
  apply congrArg (offset t c W)
  funext k
  simp only [ClusterReadings.lawEval,sum_apply,Pi.smul_apply,smul_eq_mul]

theorem gap_eq {n r : ℕ} (t : Fin n→ℝ) (tp : ∀i,0<t i) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E)
    (x w : Fin r→ℝ) (z lam : ℝ) :
    PhysicalCollision.finiteGap (Ici 0) (PhysicalCollision.expDesign t W.toContinuousLinearMap) c x w z lam =
    sInf (ClusterSharpDistance.values (fun i=>-t i) (offset t c W) (-c) x w z (massScale x w z*lam)) := by
  let f := PhysicalCollision.expDesign t W.toContinuousLinearMap
  let A := offset t c W
  let a := massScale x w z*lam
  let R := ∑i,w i • f (c+x i)
  let S := PhysicalCollision.alternatives (Ici 0) f (c+z) a
  let val := ClusterSharpDistance.values (fun i=>-t i) A (-c) x w z a
  change infDist R (PhysicalCollision.alternatives _ _ _ (lam*massScale x w z))=sInf val
  rw [mul_comm lam]
  change infDist R S=sInf val
  have dif (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ,-c≤y) :
      dist R (∫k,f k ∂shift c μ) = ‖A (ClusterObservedNorm.reading (fun i=>-t i) x w μ)‖ := by
    rw [dist_comm,dist_eq_norm,measuredMean t tp c W μ hs]
    dsimp only [R,f]
    rw [reference,←map_sub]
    rfl
  have img : (dist R) '' S = val := by
    ext u
    constructor
    · rintro ⟨v,⟨ν,p,s,m,rfl⟩,rfl⟩
      letI := p
      let μ := shift (-c) ν
      letI : IsProbabilityMeasure μ := shiftProb ..
      have hs : ∀ᵐ k ∂μ,-c≤k := by simpa only [add_zero] using shiftSupport (-c) 0 ν s
      have ma : a≤μ.real {z} := by simpa only [neg_add_cancel_left,shiftAtom] using
        (show a≤(shift (-c) ν).real {-c+(c+z)} by rw [shiftAtom];exact m)
      exact ⟨μ,shiftProb ..,hs,ma,by simpa [μ,shiftInv] using dif μ hs⟩
    · rintro ⟨μ,p,hs,m,rfl⟩
      letI := p
      refine ⟨_,⟨shift c μ,shiftProb ..,?_,by rwa [shiftAtom],rfl⟩,dif μ hs⟩
      simpa only [add_neg_cancel] using shiftSupport c (-c) μ hs
  rw [←img,infDist_eq_iInf,sInf_image']

end ClusterPhysicalDistance