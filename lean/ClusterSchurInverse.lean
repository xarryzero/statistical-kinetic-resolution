import QuotientMetric
import EndpointCone

open Set
open scoped InnerProductSpace
noncomputable section
namespace ClusterSchurInverse
open QuotientMetric ConeBudget
variable {L F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A self-adjoint full precision on the original nuisance and retained coordinates.
The bounds apply before either coordinate has been eliminated. -/
structure Data (L F : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (l u : ℝ) where
  A : L→ₗ[ℝ] L
  C : F→ₗ[ℝ] L
  D : F→ₗ[ℝ] F
  J : L→ₗ[ℝ] F
  bounds : Bounds A C D l u
  adjA : ∀x y,⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ
  adjD : ∀x y,⟪x,D y⟫_ℝ=⟪y,D x⟫_ℝ
  adjJ : ∀u v,⟪u,J v⟫_ℝ=⟪v,C u⟫_ℝ

namespace Data
variable {l u : ℝ} (d : Data L F l u)

def full : (L×F)→ₗ[ℝ](L×F) := (d.A.coprod d.C).prod (d.J.coprod d.D)

theorem blockPair (x : L) (y : F) :
    raw d.A d.C d.D x y=⟪x,(d.full (x,y)).1⟫_ℝ+⟪y,(d.full (x,y)).2⟫_ℝ := by
  change _=⟪x,d.A x+d.C y⟫_ℝ+⟪y,d.J x+d.D y⟫_ℝ
  rw [inner_add_right,inner_add_right,d.adjJ]
  dsimp [raw];ring

theorem inj (lp : 0<l) : Function.Injective d.full := by
  intro x y h
  have z : d.full (x-y)=0 := by rw [map_sub,h,sub_self]
  have v := (d.bounds (x-y).1 (x-y).2).1
  rw [d.blockPair] at v
  change l*(‖(x-y).1‖^2+‖(x-y).2‖^2)≤⟪(x-y).1,(d.full (x-y)).1⟫_ℝ+⟪(x-y).2,(d.full (x-y)).2⟫_ℝ at v
  rw [z] at v
  simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_right,add_zero] at v
  have both := nonpos_of_mul_nonpos_right v lp
  have one : (x-y).1=0 := by apply norm_eq_zero.mp;nlinarith [sq_nonneg ‖(x-y).2‖]
  have two : (x-y).2=0 := by apply norm_eq_zero.mp;nlinarith [sq_nonneg ‖(x-y).1‖]
  exact sub_eq_zero.mp (Prod.ext one two)

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ F]

def W (lp : 0<l) := LinearEquiv.ofInjectiveEndo d.full (d.inj lp)
def G (lp : 0<l) := schur (nuisanceEquiv lp d.bounds) d.C d.J d.D

omit [FiniteDimensional ℝ F] in
theorem gramBounds (lp : 0<l) : MetricBounds (d.G lp) l u :=
  schur_bounds lp d.bounds d.adjA d.adjD d.J d.adjJ

omit [FiniteDimensional ℝ F] in
theorem gInj (lp : 0<l) : Function.Injective (d.G lp) := by
  intro x y eq
  by_contra ne
  have b := ((d.gramBounds lp).bounds (x-y)).1
  have z : (d.G lp) (x-y)=0 := by rw [map_sub,eq,sub_self]
  change l*⟪x-y,x-y⟫_ℝ ≤ ⟪x-y,d.G lp (x-y)⟫_ℝ at b
  rw [z,inner_zero_right] at b
  exact (not_lt_of_ge b) (mul_pos lp (real_inner_self_pos.mpr (sub_ne_zero.mpr ne)))

def Ge (lp : 0<l) := LinearEquiv.ofInjectiveEndo (d.G lp) (d.gInj lp)

def inverseBlock (lp : 0<l) : F→ₗ[ℝ] F :=
  (LinearMap.snd ℝ L F).comp ((d.W lp).symm.toLinearMap.comp (LinearMap.inr ℝ L F))

/-- Exact block inverse, including the nuisance solution for every right hand side (0,y). -/
theorem solve (lp : 0<l) (y : F) :
    let q := (d.Ge lp).symm y
    (d.W lp).symm (0,y) = (-(nuisanceEquiv lp d.bounds).symm (d.C q),q) := by
  dsimp only
  let a := nuisanceEquiv lp d.bounds
  let q := (d.Ge lp).symm y
  have aq : d.A (a.symm (d.C q))=d.C q := a.apply_symm_apply _
  have gq : d.G lp q=y := (d.Ge lp).apply_symm_apply y
  apply (d.W lp).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change 0=d.A (-(a.symm (d.C q)))+d.C q
    rw [map_neg,aq,neg_add_cancel]
  · change y=d.J (-(a.symm (d.C q)))+d.D q
    change d.D q-d.J (a.symm (d.C q))=y at gq
    rw [map_neg,←gq];abel

/-- The UU compression of the inverse full precision is exactly the inverse
Schur complement, as equality of linear maps on the retained coordinates. -/
theorem inverse_principal (lp : 0<l) :
    d.inverseBlock lp=(d.Ge lp).symm.toLinearMap := by
  ext y
  exact congrArg Prod.snd (d.solve lp y)

omit [FiniteDimensional ℝ F] in
theorem minimum (lp : 0<l) (v : F) :
    IsLeast (Set.range (fun x:L=>raw d.A d.C d.D x v)) (energy (d.G lp) v) := by
  let a := nuisanceEquiv lp d.bounds
  let z := a.symm (d.C v)
  have eq : d.A z=d.C v := a.apply_symm_apply _
  have e : energy (d.G lp) v=⟪v,d.D v⟫_ℝ-⟪z,d.C v⟫_ℝ := by
    change ⟪v,d.D v-d.J z⟫_ℝ=_
    rw [inner_sub_right,d.adjJ]
  exact e.symm ▸ (schur_minimum lp d.bounds d.adjA v z eq).1

end Data
end ClusterSchurInverse
