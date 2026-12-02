import EndpointPhysicalFace
import NormConeDual
open scoped BigOperators InnerProductSpace Topology
open Set Metric EndpointCone EndpointPhysicalFace EndpointAnchored EndpointWitness EndpointRayMinimum
noncomputable section
namespace EndpointOneSurplus
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
def curve (m : ℕ) (t : I → ℝ) (q : I → E) (u : ℝ) := ∑ i,column m (t i) u • q i

theorem apply_curve (m : ℕ) (t : I → ℝ) (q : I → E) (b : E →L[ℝ] ℝ) (u : ℝ) :
    b (curve m t q u)=lifted m t (fun i => b (q i)) u := by
  simp [curve,lifted,smul_eq_mul,mul_comm]

theorem continuous_curve (m : ℕ) (t : I → ℝ) (q : I → E) (hp : ∀ i,0<t i) : Continuous (curve m t q) := by
  apply continuous_finset_sum; intro i _
  exact ((EndpointCompact.continuous_entry (hp _).le _).sub (EndpointCompact.continuous_entry le_rfl _)).smul continuous_const

theorem compact_endpoint [FiniteDimensional ℝ E] {m : ℕ} (hm : Even (m+1))
    {t : Fin ((m+1)+1) → ℝ} (ht : StrictMono t) (hp : ∀ i,0<t i)
    (q : Fin ((m+1)+1) → E) (hj : ∀ j : Fin m, ∑ i,a (t i) (j.val+1) • q i=0)
    {T : ℝ} (hT : 1<T) (f : E →L[ℝ] ℝ)
    (hf : ∀ u∈Icc 0 T, 0<f (curve m t q u)) :
    let v := curve m t q 1
    let u := curve m t q 0
    let w := curve m t q T
    let C := closedSpan (curve m t q '' Icc 0 T)
    (infDist (-v) C)^2 = ‖v‖^2 - max (gain v u) (gain v w) := by
  let A := curve m t q
  let S := A '' Icc 0 T
  let C := closedSpan S
  have hA := continuous_curve m t q hp
  have hS : IsCompact S := isCompact_Icc.image hA
  have hgen {z : E} (hz : z∈S) : z∈C := subset_closure (ConeBudget.PositiveSpan.gen hz)
  have hnS : ∀ z∈S,0<f z := by rintro _ ⟨u,hu,rfl⟩; exact hf u hu
  have hmem (u : ℝ) (hu : u∈Icc 0 T) : A u∈S := ⟨u,hu,rfl⟩
  have h0 := hmem _ (left_mem_Icc.mpr (zero_lt_one.trans hT).le)
  have h1 := hmem 1 ⟨zero_le_one,hT.le⟩
  have hT' := hmem _ (right_mem_Icc.mpr (zero_lt_one.trans hT).le)
  obtain ⟨z,hz,hbest⟩ := hS.exists_isMinOn ⟨_,h1⟩ f.continuous.continuousOn
  have outside : -(A 1)∉C := by
    have nonneg : C⊆{x | 0≤f x} := by
      apply closure_minimal _ (isClosed_le continuous_const f.continuous)
      intro x h; change ConeBudget.PositiveSpan S x at h
      induction h with
      | zero => simp
      | gen g => exact (hnS _ g).le
      | add _ _ a b => simpa using add_nonneg a b
      | scale a ha _ h => simpa [smul_eq_mul] using mul_nonneg ha h
    intro h; have H := nonneg h; change 0≤f (-(A 1)) at H
    exact (not_le_of_gt (hnS _ h1)) (by simpa using H)
  have conv : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    exact closed_add (closed_scale ha hx) (closed_scale hb hy)
  obtain ⟨x,b,hx,hd,he,_,hbv,hbx,hb⟩ := NormConeDual.attained (T:=C) isClosed_closure conv
    (subset_closure (ConeBudget.PositiveSpan.zero : ConeBudget.PositiveSpan S 0))
    (fun _ ha _ hx => closed_scale ha hx) (A 1) outside
  have hbS (z : E) (hz : z∈S) : 0≤b z := hb z (hgen hz)
  have bj (j : Fin m) : ∑ i,b (q i)*a (t i) (j.val+1)=0 := by
    simpa [smul_eq_mul,mul_comm] using congrArg (fun y => b y) (hj j)
  have face := physical_face hm ht hp (fun i => b (q i)) bj
    (by rw [←apply_curve]; exact hbv.symm ▸ hd)
    hT (by intro u hu; rw [←apply_curve]; exact hbS _ (hmem _ hu))
  have hh := two_endpoint hS (A 1) (A 0) (A T) h0 hT'
    (fun e => (hnS _ h0).ne' (by rw [e,map_zero]))
    (fun e => (hnS _ hT').ne' (by rw [e,map_zero]))
    f b (f z) (hnS _ hz) (fun p hp => hbest hp) hbS hx hbx (by
      intro y hy
      have H := infDist_le_dist_of_mem (x:=-(A 1)) hy
      rw [dist_eq_norm,show -(A 1)-y = -(A 1+y) by abel,norm_neg,←he] at H
      exact sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _)) H) (by
      rcases face with ef|ef
      · left; rintro _ ⟨u,hu,rfl⟩ e
        exact congrArg A (ef u hu ((apply_curve _ _ _ _ _).symm.trans e))
      · right; rintro _ ⟨u,hu,rfl⟩ e
        exact congrArg A (ef u hu ((apply_curve _ _ _ _ _).symm.trans e)))
  rwa [he] at hh
end EndpointOneSurplus