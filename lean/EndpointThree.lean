import EndpointAperture
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped InnerProductSpace
noncomputable section
namespace EndpointThree
open EndpointAperture
abbrev E := EuclideanSpace ℝ (Fin 3)
def vec (a b c : ℝ) : E := !₂[a,b,c]
theorem ip (a b c d e f : ℝ) :
    ⟪vec a b c,vec d e f⟫_ℝ = a*d+b*e+c*f := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change d*a+e*b+f*c=a*d+b*e+c*f
  ring

def obs (a b d x : ℝ) := vec (a*x) (b*x^2) (d*x^3)
def tangent (a b d c : ℝ) := vec a (2*c*b) (3*c^2*d)
def second (b d c y : ℝ) := vec 0 b (d*(3*c+y))
def dropT (p q : E) := q - (⟪p,q⟫_ℝ/⟪p,p⟫_ℝ) • p
def U (a b d c y : ℝ) := dropT (tangent a b d c) (second b d c y)
def D (a b d c : ℝ) := a^2+(2*c*b)^2+(3*c^2*d)^2
def H (a b d c x y : ℝ) :=
  a^2*b^2 + a^2*d^2*(3*c+x)*(3*c+y) + b^2*d^2*c^2*(3*c+2*x)*(3*c+2*y)

theorem curve_expansion (a b d c y : ℝ) :
  obs a b d (c+y)-obs a b d c = y • tangent a b d c + y^2 • second b d c y := by
  ext i
  fin_cases i <;> simp [obs,tangent,second,vec] <;> ring

theorem D_pos {a b d c : ℝ} (ha : 0<a) : 0<D a b d c := by
  unfold D; positivity

theorem tangent_norm (a b d c : ℝ) : ⟪tangent a b d c,tangent a b d c⟫_ℝ = D a b d c := by
  rw [tangent,ip]; unfold D; ring

theorem drop_orth (p q : E) (hp : ⟪p,p⟫_ℝ ≠ 0) : ⟪p,dropT p q⟫_ℝ=0 := by
  rw [dropT,inner_sub_right,real_inner_smul_right]; field_simp only [hp]; ring

theorem residual (a b d c y : ℝ) (ha : 0<a) :
  dropT (tangent a b d c) (obs a b d (c+y)-obs a b d c) = y^2 • U a b d c y := by
  rw [curve_expansion]
  let p := tangent a b d c
  let q := second b d c y
  change dropT p (y • p + y^2 • q)= y^2 • dropT p q
  have hn : ⟪p,p⟫_ℝ ≠ 0 := by change ⟪tangent a b d c,tangent a b d c⟫_ℝ ≠ 0; rw [tangent_norm]; exact (D_pos ha).ne'
  simp only [dropT,inner_add_right,real_inner_smul_right,smul_sub,smul_smul]
  rw [show (y*⟪p,p⟫_ℝ+y^2*⟪p,q⟫_ℝ)/⟪p,p⟫_ℝ=y+y^2*(⟪p,q⟫_ℝ/⟪p,p⟫_ℝ) by field_simp only [hn]]
  rw [add_smul]; abel

theorem dropped_gram (p q r : E) (hp : ⟪p,p⟫_ℝ ≠ 0) :
    ⟪p,p⟫_ℝ*⟪dropT p q,dropT p r⟫_ℝ =
    ⟪p,p⟫_ℝ*⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ*⟪p,r⟫_ℝ := by
  simp only [dropT,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm q p]; field_simp only [hp]; ring

theorem gram_identity {a b d c : ℝ} (ha : 0<a) (x y : ℝ) :
    D a b d c * gram (U a b d c) x y = H a b d c x y := by
  rw [← tangent_norm,gram,U,U,dropped_gram _ _ _ (by rw [tangent_norm]; exact (D_pos ha).ne')]
  unfold tangent second H
  simp only [ip]; ring

theorem H_pos {a b d c x y : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c)
    (hx : -c≤x) (hy : -c≤y) : 0 < H a b d c x y := by
  have hx1 : 0≤3*c+x := by linarith
  have hy1 : 0≤3*c+y := by linarith
  have hx2 : 0≤3*c+2*x := by linarith
  have hy2 : 0≤3*c+2*y := by linarith
  unfold H
  positivity

theorem minor (a b d c x y z : ℝ) :
    H a b d c x y*H a b d c y z-H a b d c x z*H a b d c y y =
    (y-x)*(z-y)*(a*b*d)^2 * D a b d c := by
  unfold H D; ring
end EndpointThree
namespace EndpointThree
open EndpointAperture
def site (a b d c : ℝ) (x : Set.Icc (-c) (1-c)) := U a b d c x

theorem gram_at {a b d c : ℝ} (ha : 0<a) (x y : Set.Icc (-c) (1-c)) :
    gram (site a b d c) x y = H a b d c x y / D a b d c := by
  apply (eq_div_iff (D_pos ha).ne').2
  rw [mul_comm]; exact gram_identity ha x y

theorem site_pos {a b d c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (x y : Set.Icc (-c) (1-c)) :
    0 < gram (site a b d c) x y := by
  rw [gram_at ha]; exact div_pos (H_pos ha hb hc x.property.1 y.property.1) (D_pos ha)

theorem site_nonzero {a b d c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (x : Set.Icc (-c) (1-c)) :
    site a b d c x ≠ 0 := by
  intro hx; have h := site_pos (d:=d) ha hb hc x x
  rw [gram,hx,inner_zero_left] at h; exact (lt_irrefl _ h)

theorem site_order {a b d c : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (x y z : Set.Icc (-c) (1-c)) (hxy : x<y) (hyz : y<z) :
    gram (site a b d c) x z * gram (site a b d c) y y <
    gram (site a b d c) x y * gram (site a b d c) y z := by
  simp only [gram_at ha,div_mul_div_comm]
  apply (div_lt_div_iff_of_pos_right (mul_pos (D_pos ha) (D_pos ha))).2
  apply sub_pos.mp; rw [minor]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz))
    (sq_pos_of_pos (mul_pos (mul_pos ha hb) hd))) (D_pos ha)

def first (c : ℝ) : Set.Icc (-c) (1-c) := ⟨-c,le_refl _,by linarith⟩
def last (c : ℝ) : Set.Icc (-c) (1-c) := ⟨1-c,by constructor <;> linarith⟩
def centre {c : ℝ} (hc : 0≤c) (hc1 : c≤1) : Set.Icc (-c) (1-c) := ⟨0,by constructor <;> linarith⟩

/-- Full continuum, both physical endpoints, freely chosen diagonal channel scales,
and optimization over every admissible Hilbert-space precision and closed positive span. -/
theorem physical_sharp {a b d c m M : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hc : 0≤c) (hc1 : c≤1) (hm : 0<m) (hM : m≤M) :
    let u := site a b d c
    let o := centre hc hc1
    let S := Set.range (fun i => unit (u i))
    let C := min (pair u o (first c)) (pair u o (last c))
    IsLeast (ConeBudget.possible m M (unit (u o)) {w | w ∈ closure {x | ConeBudget.PositiveSpan S x} ∧ ‖w‖=1})
      (BudgetDistortion.worstSq m M C) :=
  sharp_budget _ (site_nonzero ha hb hc) (site_pos ha hb hc) (site_order ha hb hd)
    (first c) (centre hc hc1) (last c) (fun i => i.property.1) (fun i => i.property.2) hm hM

/-- Raw whitened readings at times τ, 2τ, 3τ become this exact cubic in survival. -/
theorem exponential_observations (a b d τ k : ℝ) :
    obs a b d (Real.exp (-τ*k)) =
    vec (a*Real.exp (-τ*k)) (b*Real.exp (-(2*τ)*k)) (d*Real.exp (-(3*τ)*k)) := by
  have h₂ : -(2*τ)*k = (-τ*k)+(-τ*k) := by ring
  have h₃ : -(3*τ)*k = (-τ*k)+(-τ*k)+(-τ*k) := by ring
  rw [h₂,h₃]; simp only [Real.exp_add,obs,pow_two,pow_succ]; ring_nf
end EndpointThree

