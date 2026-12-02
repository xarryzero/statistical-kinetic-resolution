import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set
open scoped InnerProductSpace
noncomputable section
namespace CubicClip
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (R d : E) (M : ℝ) := by
  classical
  exact if d=0 then 0 else max 0 (min M (-⟪R,d⟫_ℝ / ‖d‖^2))

theorem exact (R d : E) (M : ℝ) (hm : 0≤M) :
    weight R d M ∈ Icc 0 M ∧ ∀p∈Icc 0 M, ‖R+weight R d M • d‖^2 ≤ ‖R+p • d‖^2 := by
  classical
  by_cases dz : d=0
  · simp [weight,dz,hm]
  let u := -⟪R,d⟫_ℝ / ‖d‖^2
  let x := max 0 (min M u)
  have hden : 0<‖d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr dz)
  have score : u*‖d‖^2 = -⟪R,d⟫_ℝ := div_mul_cancel₀ _ hden.ne'
  have mus (t : ℝ) : ‖R+t • d‖^2 = ‖R‖^2+2*t*⟪R,d⟫_ℝ+t^2*‖d‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm d R]
    ring
  have hx : x∈Icc 0 M := ⟨le_max_left ..,max_le hm (min_le_left ..)⟩
  have wx : weight R d M=x := by simp [weight,dz,x,u]
  refine ⟨wx ▸ hx,?_⟩
  intro p hp
  have gradient : 0≤(p-x)*(x-u) := by
    by_cases lo : u≤0
    · have eq : x=0 := max_eq_left ((min_le_right M u).trans lo)
      rw [eq,sub_zero,zero_sub]
      exact mul_nonneg hp.1 (neg_nonneg.mpr lo)
    by_cases hi : M≤u
    · have eq : x=M := by simp [x,min_eq_left hi,max_eq_right hm]
      rw [eq];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp.2) (sub_nonpos.mpr hi)
    have eq : x=u := by simp [x,min_eq_right (le_of_not_ge hi),max_eq_right (le_of_not_ge lo)]
    simp [eq]
  rw [wx,mus,mus]
  nlinarith only [mul_nonneg (sq_nonneg (p-x)) hden.le,
    mul_nonneg gradient hden.le, congrArg (fun q : ℝ => 2*(p-x)*q) score]

end CubicClip
#print axioms CubicClip.exact
