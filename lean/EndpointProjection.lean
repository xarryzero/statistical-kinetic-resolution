import EndpointBinet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped BigOperators
open Matrix
noncomputable section
namespace EndpointProjection
variable {N L Q : Type*} [Fintype N] [Fintype L] [Fintype Q]
  [DecidableEq L] [DecidableEq Q]

def cols (l : Matrix N L ℝ) (u : Matrix N Q ℝ) : Matrix N (L ⊕ Q) ℝ :=
  fun i => Sum.elim (l i) (u i)

def shear (c : Matrix L Q ℝ) : Matrix (L⊕Q) (L⊕Q) ℝ := fromBlocks 1 c 0 1

theorem det_shear (c : Matrix L Q ℝ) : (shear c).det=1 := by
  simp [shear,det_fromBlocks_zero₂₁]

omit [Fintype N] in
theorem adjust (l : Matrix N L ℝ) (u : Matrix N Q ℝ) (c : Matrix L Q ℝ) :
    cols l u * shear c = cols l (l*c+u) := by
  ext i (j | j)
  · simp [Matrix.mul_apply, shear,cols,Fintype.sum_sum_type,fromBlocks,Matrix.one_apply]
  · simp [Matrix.mul_apply, shear,cols,Fintype.sum_sum_type,fromBlocks,Matrix.one_apply]

omit [Fintype L] [Fintype Q] [DecidableEq L] [DecidableEq Q] in
theorem mixed (l : Matrix N L ℝ) (u v : Matrix N Q ℝ) :
    (cols l u).transpose * (cols l v) =
    fromBlocks (l.transpose*l) (l.transpose*v) (u.transpose*l) (u.transpose*v) := by
  ext (i | i) (j | j) <;> rfl

theorem gram_det (l : Matrix N L ℝ) (u v : Matrix N Q ℝ) (c d : Matrix L Q ℝ)
    (hp : l.transpose*v=0) :
    ((cols l (l*c+u)).transpose * cols l (l*d+v)).det =
      (l.transpose*l).det*(u.transpose*v).det := by
  rw [← adjust,← adjust,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (cols l u).transpose,
    Matrix.det_mul,Matrix.det_mul,det_transpose,det_shear,det_shear,one_mul,mul_one,mixed,hp,det_fromBlocks_zero₁₂]

/-- Explicit Gram matrix form of the orthogonal residual. -/
def coeff (l : Matrix N L ℝ) (v : Matrix N Q ℝ) :=
  (l.transpose*l)⁻¹*(l.transpose*v)
def residual (l : Matrix N L ℝ) (v : Matrix N Q ℝ) := v-l*coeff l v

omit [Fintype Q] [DecidableEq Q] in
theorem orthogonal (l : Matrix N L ℝ) (v : Matrix N Q ℝ) (hr : IsUnit (l.transpose*l).det) :
    l.transpose * residual l v = 0 := by
  rw [residual,Matrix.mul_sub,← Matrix.mul_assoc,coeff,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hr,
    Matrix.one_mul,sub_self]

theorem determinant (l : Matrix N L ℝ) (x y : Matrix N Q ℝ) (hr : IsUnit (l.transpose*l).det) :
    ((cols l x).transpose * cols l y).det =
      (l.transpose*l).det*((residual l x).transpose*residual l y).det := by
  have h := gram_det l (residual l x) (residual l y) (coeff l x) (coeff l y) (orthogonal l y hr)
  simpa only [residual,add_sub_cancel] using h

/-- Strict positivity transfers from the raw, anchored collocation minors to every
selected projected mixed Gram determinant, in any finite channel dimension. -/
theorem projected_positive (l : Matrix N L ℝ) (x y : Matrix N Q ℝ)
    (hr : 0 < (l.transpose*l).det)
    (h : ∀ p : L⊕Q → N, Function.Injective p →
      0 < EndpointBinet.minorRows (cols l x) p * EndpointBinet.minorRows (cols l y) p)
    (hex : ∃ p : L⊕Q → N, Function.Injective p) :
    0 < ((residual l x).transpose*residual l y).det := by
  have pos := EndpointBinet.positive_mixed_gram (cols l x) (cols l y) h hex
  rw [determinant _ _ _ (isUnit_iff_ne_zero.mpr hr.ne')] at pos
  exact pos_of_mul_pos_right pos hr.le
end EndpointProjection