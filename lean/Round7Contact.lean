import Round7Interfaces
import CubicCriticalPhysical

open Polynomial Finset Filter
open scoped Topology BigOperators
noncomputable section

namespace Round7Contact

/-- The interval test expressed directly in the tilted corner functional, after
subtracting the prescribed query atom. The quadrature need only be exact to
degree 2r-1, and companion signs are determined without assuming their support. -/
theorem interval_from_tilted_quadrature {r : ℕ} (y w : Fin r → ℝ)
    (hy : Function.Injective y) (hw : ∀ i, 0 < w i)
    (L : ℝ[X] →ₗ[ℝ] ℝ) (z a A B : ℝ)
    (exactQ : ∀ q : ℝ[X], q.natDegree < 2*r →
        L q = a*q.eval z + ∑ i, w i*q.eval (y i)) :
    (∀ i, y i ∈ Set.Icc A B) ↔ ∀ p : ℝ[X], p.natDegree < r →
      a*(z-A)*(p.eval z)^2 ≤ L ((X-C A)*p^2) ∧
      a*(B-z)*(p.eval z)^2 ≤ L ((C B-X)*p^2) := by
  rw [Round7Interfaces.companion_interval_iff y w hy hw A B]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hd : ((X-C A)*p^2).natDegree < 2*r := by
    have h : ((X-C A)*p^2).natDegree ≤ (X-C A).natDegree+(p^2).natDegree := natDegree_mul_le
    rw [natDegree_X_sub_C, natDegree_pow] at h
    omega
  have he : ((C B-X)*p^2).natDegree < 2*r := by
    have eq : (C B-X : ℝ[X]) = -(X-C B) := by ring
    rw [eq, neg_mul, natDegree_neg]
    have h : ((X-C B)*p^2).natDegree ≤ (X-C B).natDegree+(p^2).natDegree := natDegree_mul_le
    rw [natDegree_X_sub_C, natDegree_pow] at h
    omega
  rw [exactQ _ hd, exactQ _ he]
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, ← mul_assoc]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

/-- The endpoint bracket in the two-site stationary competitor after clearing
the normalized quadratic coefficient. Its sign tests the endpoint potential
when that coefficient is positive. Here v = s/h. -/
def endpointScore (t l h c v : ℝ) : ℝ :=
  let m₂ := t+(1-t)*v^2
  let m₃ := t+(1-t)*v^3
  let b₂ := m₂-c*h*m₃
  b₂+(h*m₃-c*b₂)*(l+2*h*v)

/-- Any differentiable zero branch of the actual normalized cubic endpoint
score has the stated slope. The derivative of the moving free node cancels. -/
theorem switch_branch_slope {t β l p q : ℝ} (hβ : 0 < β)
    (odds : (1-t)*β=t) (half : l^2=1/4)
    (c v : ℝ → ℝ) (c0 : c 0 = 1/l) (v0 : v 0 = -β)
    (dc : HasDerivAt c p 0) (dv : HasDerivAt v q 0)
    (branch : (fun h => endpointScore t l h (c h) (v h)) =ᶠ[𝓝 0] fun _ => 0) :
    p = 1+7*β := by
  have hl : l≠0 := by intro h; rw [h] at half; norm_num at half
  have H2 := (hasDerivAt_const (0:ℝ) t).add ((dv.pow 2).const_mul (1-t))
  have H3 := (hasDerivAt_const (0:ℝ) t).add ((dv.pow 3).const_mul (1-t))
  have T := hasDerivAt_id (0:ℝ)
  have B2 := H2.sub ((dc.mul T).mul H3)
  have S := B2.add (((T.mul H3).sub (dc.mul B2)).mul
    ((hasDerivAt_const (0:ℝ) l).add ((T.const_mul 2).mul dv)))
  have flat := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq branch
  have E := S.unique flat
  simp only [c0,v0,id_eq,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,zero_sub,
    Nat.reduceSub,Function.const_apply] at E
  have m2 : t + (1-t)*(-β)^2 = β := by linear_combination (β-1)*odds
  have m3 : t + (1-t)*(-β)^3 = β*(1-β) := by linear_combination -(β^2-β+1)*odds
  simp only [m2,m3] at E
  field_simp [hl] at E
  have fact : ((1-β-p)*l^2+2*β)*(l^3*β)=0 := by linear_combination E
  have root := (mul_eq_zero.mp fact).resolve_right (mul_ne_zero (pow_ne_zero _ hl) hβ.ne')
  rw [half] at root
  linarith

end Round7Contact
