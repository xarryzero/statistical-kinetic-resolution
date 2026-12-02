import SeparationGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped InnerProductSpace BigOperators
namespace CovarianceRealization
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def axis (R x : E) : ℝ := ⟪R,x⟫_ℝ / ⟪R,R⟫_ℝ
def perp (R x : E) : E := x - axis R x • R

/-- The operator bbᵀ + I − RRᵀ/(RᵀR), expressed without a choice of basis. -/
def metric (b R : E) : E →ₗ[ℝ] E where
  toFun x := ⟪b,x⟫_ℝ • b + perp R x
  map_add' x y := by
    simp [perp,axis,inner_add_right,add_div,add_smul]; abel
  map_smul' a x := by
    simp [perp,axis,real_inner_smul_right,smul_sub,smul_add,smul_smul,mul_div_assoc]

theorem pair_residual {ι : Type*} (S : Finset ι) (a : ι → ℝ) (v : ι → E) (b t : E)
    (ht : ⟪b,t⟫_ℝ = 1) (hv : ∀ i ∈ S, ⟪b,v i⟫_ℝ=0) :
    ⟪b,t+∑ i ∈ S, a i • v i⟫_ℝ=1 := by
  simp only [inner_add_right,inner_sum,real_inner_smul_right,ht,add_eq_left]
  exact Finset.sum_eq_zero (fun i hi => by rw [hv i hi,mul_zero])

theorem normalized_ne {b R : E} (h : ⟪b,R⟫_ℝ=1) : R ≠ 0 := by
  intro he; simp [he] at h

theorem pair_perp (R x : E) : ⟪R,perp R x⟫_ℝ=0 := by
  by_cases h : R=0
  · simp [h]
  · have hn : ⟪R,R⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr h).ne'
    simp [perp,axis,inner_sub_right,real_inner_smul_right,hn]

theorem metric_symm (b R x y : E) : ⟪x,metric b R y⟫_ℝ=⟪metric b R x,y⟫_ℝ := by
  change ⟪x,⟪b,y⟫_ℝ • b+perp R y⟫_ℝ = ⟪⟪b,x⟫_ℝ • b+perp R x,y⟫_ℝ
  simp only [perp,axis,inner_add_right,inner_add_left,inner_sub_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x b,real_inner_comm x R]; ring

theorem pairing (b R x : E) :
    ⟪x,metric b R x⟫_ℝ=⟪b,x⟫_ℝ^2+‖perp R x‖^2 := by
  change ⟪x,⟪b,x⟫_ℝ • b+perp R x⟫_ℝ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_comm x b]
  have h : x = perp R x+axis R x • R := by simp [perp]
  have H : ⟪x,perp R x⟫_ℝ = ‖perp R x‖^2 := by
    calc
      _ = ⟪perp R x+axis R x • R,perp R x⟫_ℝ := congrArg (fun u => ⟪u,perp R x⟫_ℝ) h
      _ = _ := by rw [inner_add_left,real_inner_smul_left,pair_perp,real_inner_self_eq_norm_sq]; ring
  rw [H]; ring

theorem metric_residual {b R : E} (h : ⟪b,R⟫_ℝ=1) : metric b R R=b := by
  have hn : ⟪R,R⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr (normalized_ne h)).ne'
  change ⟪b,R⟫_ℝ • b+perp R R=_
  simp [perp,axis,h,hn]

theorem on_axis {b R x : E} (h : ⟪b,R⟫_ℝ=1) (hz : perp R x=0) :
    x=⟪b,x⟫_ℝ • R := by
  have hx : x=axis R x • R := sub_eq_zero.mp hz
  have hb : ⟪b,x⟫_ℝ=axis R x := by
    calc
      _ = ⟪b,axis R x • R⟫_ℝ := congrArg (fun u => ⟪b,u⟫_ℝ) hx
      _ = _ := by simp [real_inner_smul_right,h]
  rw [hb]; exact hx

theorem positive_definite {b R : E} (h : ⟪b,R⟫_ℝ=1) {x : E} (hx : x≠0) :
    0<⟪x,metric b R x⟫_ℝ := by
  rw [pairing]
  by_contra! H
  have b0 : ⟪b,x⟫_ℝ=0 := by nlinarith [sq_nonneg ⟪b,x⟫_ℝ,sq_nonneg ‖perp R x‖]
  have p0 : ‖perp R x‖=0 := by nlinarith [sq_nonneg ⟪b,x⟫_ℝ,sq_nonneg ‖perp R x‖]
  have Hx := on_axis h (norm_eq_zero.mp p0)
  exact hx (by simpa [b0] using Hx)

theorem least_norm_unique {b R x : E} (h : ⟪b,R⟫_ℝ=1) (hx : 1≤⟪b,x⟫_ℝ) :
    1≤⟪x,metric b R x⟫_ℝ ∧ (⟪x,metric b R x⟫_ℝ=1 ↔ x=R) := by
  rw [pairing]
  have hs : (1:ℝ)≤⟪b,x⟫_ℝ^2 := by nlinarith [sq_nonneg (⟪b,x⟫_ℝ-1)]
  constructor
  · nlinarith [sq_nonneg ‖perp R x‖]
  constructor
  · intro he
    have hg : ‖perp R x‖=0 := by nlinarith
    have hb : ⟪b,x⟫_ℝ=1 := by nlinarith [sq_nonneg (⟪b,x⟫_ℝ-1)]
    simpa [hb] using on_axis h (norm_eq_zero.mp hg)
  · rintro rfl
    rw [←pairing,metric_residual h,real_inner_comm,h]

theorem metric_bijective {b R : E} (h : ⟪b,R⟫_ℝ=1) : Function.Bijective (metric b R) := by
  have hn : ⟪R,R⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr (normalized_ne h)).ne'
  constructor
  · intro x y he
    by_contra hxy
    have hp := positive_definite h (sub_ne_zero.mpr hxy)
    rw [map_sub, he, sub_self,inner_zero_right] at hp
    exact (lt_irrefl _) hp
  · intro y
    let v := y-⟪R,y⟫_ℝ • b
    let z := ⟪R,y⟫_ℝ-⟪b,v⟫_ℝ
    have hrb : ⟪R,b⟫_ℝ=1 := by rw [real_inner_comm,h]
    have hv : ⟪R,v⟫_ℝ=0 := by simp [v,inner_sub_right,real_inner_smul_right,hrb]
    have hb : ⟪b,v+z • R⟫_ℝ=⟪R,y⟫_ℝ := by
      rw [inner_add_right,real_inner_smul_right,h]; dsimp [z]; ring
    have hz : axis R (v+z • R)=z := by
      simp [axis,inner_add_right,real_inner_smul_right,hv,hn]
    refine ⟨v+z • R,?_⟩
    change ⟪b,v+z • R⟫_ℝ • b + ((v+z • R)-axis R (v+z • R) • R) = y
    rw [hb,hz]; dsimp [v]; abel

theorem metric_dual_pairing {b R : E} (h : ⟪b,R⟫_ℝ=1) :
    let e := LinearEquiv.ofBijective (metric b R) (metric_bijective h)
    ⟪b,e.symm b⟫_ℝ=1 := by
  intro e
  have he : e R=b := metric_residual h
  rw [show e.symm b=R by rw [←he,e.symm_apply_apply],h]

end
end CovarianceRealization
#print axioms CovarianceRealization.least_norm_unique
