import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

open scoped InnerProductSpace
open Set
namespace SeparationGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def margin (M : Set E) (m : E) : Set ℝ :=
  {s | ∃ b : E, ‖b‖ ≤ 1 ∧ ∀ y ∈ M, s ≤ ⟪b,y-m⟫_ℝ}

/-- The optimal separating hyperplane for the entire closed convex alternative,
including zero-distance degeneracy. Whitening is an external coordinate choice. -/
theorem optimal_margin [CompleteSpace E] (M : Set E) (m : E) (hne : M.Nonempty) (hc : IsClosed M)
    (hv : Convex ℝ M) :
    IsGreatest (margin M m) (⨅ w : M, ‖m-(w:E)‖) := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv m
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hv hz).1 he
  rw [←he,norm_sub_rev]
  constructor
  · by_cases h : z=m
    · subst z; refine ⟨0,by simp,?_⟩; intro y hy; simp
    · have hn : 0<‖z-m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      refine ⟨(‖z-m‖)⁻¹ • (z-m),?_,?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      · intro y hy
        have h1 := hp y hy
        rw [← neg_sub z m, inner_neg_left,neg_nonpos] at h1
        have h2 : y-m = (y-z)+(z-m) := by abel
        rw [real_inner_smul_left,h2,inner_add_right, real_inner_self_eq_norm_sq]
        rw [←div_eq_inv_mul, le_div_iff₀ hn]
        linarith [h1]
  · rintro s ⟨b,hb,hlo⟩
    exact (hlo z hz).trans ((real_inner_le_norm b (z-m)).trans
      (by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg (z-m))))

/-- Characterizes the designs for which the projected local jet alone is sharp.
Apply in the orthogonal complement to the lower-order jets, with M the remote cone. -/
theorem no_remote_gain (M : Set E) (v : E) (h0 : (0:E) ∈ M) (hc : Convex ℝ M) :
    (‖v‖ = ⨅ w : M, ‖-v-(w:E)‖) ↔ ∀ u ∈ M, 0 ≤ ⟪v,u⟫_ℝ := by
  simpa using (norm_eq_iInf_iff_real_inner_le_zero (u:=-v) hc h0)

end
end SeparationGeometry
#print axioms SeparationGeometry.optimal_margin
#print axioms SeparationGeometry.no_remote_gain

