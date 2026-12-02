import ConeBudget
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped InnerProductSpace
namespace QuotientMetric
noncomputable section
variable {L F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Raw quadratic in orthonormal nuisance and observable blocks. -/
def raw (A : L →ₗ[ℝ] L) (C : F →ₗ[ℝ] L) (D : F →ₗ[ℝ] F) (x : L) (y : F) :=
  ⟪x,A x⟫_ℝ + 2*⟪x,C y⟫_ℝ + ⟪y,D y⟫_ℝ

def Bounds (A : L →ₗ[ℝ] L) (C : F →ₗ[ℝ] L) (D : F →ₗ[ℝ] F) (m M : ℝ) :=
  ∀ x y, m*(‖x‖^2+‖y‖^2) ≤ raw A C D x y ∧ raw A C D x y ≤ M*(‖x‖^2+‖y‖^2)

theorem nuisance_coercive {A : L →ₗ[ℝ] L} {C : F →ₗ[ℝ] L} {D : F →ₗ[ℝ] F}
    {m M : ℝ} (hb : Bounds A C D m M) (x : L) :
    m*‖x‖^2 ≤ ⟪x,A x⟫_ℝ := by simpa [raw] using (hb x 0).1

theorem nuisance_injective {A : L →ₗ[ℝ] L} {C : F →ₗ[ℝ] L} {D : F →ₗ[ℝ] F}
    {m M : ℝ} (hm : 0<m) (hb : Bounds A C D m M) : Function.Injective A := by
  intro x y hxy
  by_contra hne
  have h := nuisance_coercive hb (x-y)
  rw [map_sub,hxy,sub_self,inner_zero_right] at h
  exact (not_lt_of_ge h) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))

/-- Construct the inverse nuisance block solely from coercivity. -/
def nuisanceEquiv [FiniteDimensional ℝ L] {A : L →ₗ[ℝ] L} {C : F →ₗ[ℝ] L}
    {D : F →ₗ[ℝ] F} {m M : ℝ} (hm : 0<m) (hb : Bounds A C D m M) :
    L ≃ₗ[ℝ] L := LinearEquiv.ofInjectiveEndo A (nuisance_injective hm hb)

theorem square_completion (A : L →ₗ[ℝ] L) (C : F →ₗ[ℝ] L) (D : F →ₗ[ℝ] F)
    (hA : ∀ x y, ⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ) (x z : L) (y : F) (hz : A z=C y) :
    raw A C D x y=⟪y,D y⟫_ℝ-⟪z,C y⟫_ℝ+⟪x+z,A (x+z)⟫_ℝ := by
  simp only [raw,map_add,inner_add_left,inner_add_right]
  rw [hA z x,hz]; ring

theorem schur_minimum {A : L →ₗ[ℝ] L} {C : F →ₗ[ℝ] L} {D : F →ₗ[ℝ] F}
    {m M : ℝ} (hm : 0<m) (hb : Bounds A C D m M)
    (hA : ∀ x y, ⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ) (y : F) (z : L) (hz : A z=C y) :
    IsLeast (Set.range (fun x => raw A C D x y)) (⟪y,D y⟫_ℝ-⟪z,C y⟫_ℝ) ∧
    (∀ x, raw A C D x y=⟪y,D y⟫_ℝ-⟪z,C y⟫_ℝ ↔ x= -z) := by
  have H := fun x => square_completion A C D hA x z y hz
  have h0 := H (-z)
  simp only [neg_add_cancel,map_zero,inner_zero_right,add_zero] at h0
  constructor
  · refine ⟨⟨-z,h0⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    change _ ≤ raw A C D x y
    rw [H]
    have h := nuisance_coercive hb (x+z)
    linarith [mul_nonneg hm.le (sq_nonneg ‖x+z‖)]
  · intro x
    constructor
    · intro h
      have hv := nuisance_coercive hb (x+z)
      have hx : x+z=0 := by
        apply norm_eq_zero.mp
        have Hnz : 0 ≤ ‖x+z‖ := norm_nonneg _
        have Hsq : m*‖x+z‖^2 ≤ 0 := by linarith [H x]
        by_contra! hpos
        have hpos' : 0 < ‖x+z‖ := lt_of_le_of_ne Hnz (Ne.symm hpos)
        exact (not_lt_of_ge Hsq) (mul_pos hm (sq_pos_of_pos hpos'))
      exact eq_neg_of_add_eq_zero_left hx
    · rintro rfl; exact h0

/-- Schur form D−J A⁻¹ C. The supplied J is the adjoint block in the raw
symmetric precision. Its action is checked through the pairing equation. -/
def schur (E : L ≃ₗ[ℝ] L) (C : F →ₗ[ℝ] L) (J : L →ₗ[ℝ] F) (D : F →ₗ[ℝ] F) :=
  D-J.comp (E.symm.toLinearMap.comp C)

theorem schur_bounds [FiniteDimensional ℝ L] {A : L →ₗ[ℝ] L} {C : F →ₗ[ℝ] L}
    {D : F →ₗ[ℝ] F} {m M : ℝ} (hm : 0<m) (hb : Bounds A C D m M)
    (hA : ∀ x y, ⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ) (hD : ∀ x y, ⟪x,D y⟫_ℝ=⟪y,D x⟫_ℝ)
    (J : L →ₗ[ℝ] F) (hJ : ∀ u v, ⟪u,J v⟫_ℝ=⟪v,C u⟫_ℝ) :
    ConeBudget.MetricBounds (schur (nuisanceEquiv hm hb) C J D) m M := by
  let e := nuisanceEquiv hm hb
  let invC := fun u => e.symm (C u)
  have Hz : ∀ u, A (invC u)=C u := fun u => e.apply_symm_apply (C u)
  have pair : ∀ u v, ConeBudget.form (schur e C J D) u v = ⟪u,D v⟫_ℝ-⟪invC v,C u⟫_ℝ := by
    intro u v
    change ⟪u,D v-J (invC v)⟫_ℝ=_
    rw [inner_sub_right,hJ]
  constructor
  · intro u v
    rw [pair,pair,hD u v,←Hz u,←Hz v,hA]
  · intro y
    have hmin := (schur_minimum hm hb hA y (invC y) (Hz y)).1
    have hval := ((schur_minimum hm hb hA y (invC y) (Hz y)).2 _).2 rfl
    have hlo := (hb (-(invC y)) y).1
    have hhi := (hb 0 y).2
    have hcmp := hmin.2 (Set.mem_range_self (0:L))
    change _ ≤ ConeBudget.form (schur e C J D) y y ∧ ConeBudget.form (schur e C J D) y y ≤ _
    rw [pair,real_inner_self_eq_norm_sq]
    rw [hval] at hlo
    constructor
    · nlinarith [mul_nonneg hm.le (sq_nonneg ‖-(invC y)‖)]
    · simpa using hcmp.trans hhi

/-- The image of all admissible raw precision blocks under nuisance elimination. -/
def attainableSchurs (L F : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ L]
    (m M : ℝ) (hm : 0<m) : Set (F →ₗ[ℝ] F) :=
  {G | ∃ (A : L →ₗ[ℝ] L) (C : F →ₗ[ℝ] L) (D : F →ₗ[ℝ] F) (J : L →ₗ[ℝ] F)
    (hb : Bounds A C D m M),
    (∀ x y, ⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ) ∧ (∀ x y, ⟪x,D y⟫_ℝ=⟪y,D x⟫_ℝ) ∧
    (∀ u v, ⟪u,J v⟫_ℝ=⟪v,C u⟫_ℝ) ∧ G=schur (nuisanceEquiv hm hb) C J D}

/-- Every admissible quotient precision occurs, including the extremal stretch.
A raw witness adjoins the scalar precision m on the nuisance block. -/
theorem schur_range (L F : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ L]
    {m M : ℝ} (hm : 0<m) (hM : m≤M) :
    attainableSchurs L F m M hm = {G | ConeBudget.MetricBounds G m M} := by
  ext G
  constructor
  · rintro ⟨A,C,D,J,hb,hA,hD,hJ,rfl⟩
    exact schur_bounds hm hb hA hD J hJ
  · intro hG
    change ConeBudget.MetricBounds G m M at hG
    let A : L →ₗ[ℝ] L := m • LinearMap.id
    have hA : ∀ x y, ⟪x,A y⟫_ℝ=⟪y,A x⟫_ℝ := by
      intro x y
      simp [A,real_inner_smul_right,real_inner_comm x y]
    have hb : Bounds A (0 : F →ₗ[ℝ] L) G m M := by
      intro x y
      have h := hG.bounds y
      rw [real_inner_self_eq_norm_sq] at h
      change _ ≤ ⟪x,A x⟫_ℝ+2*⟪x,(0 : F →ₗ[ℝ] L) y⟫_ℝ+⟪y,G y⟫_ℝ ∧ _ ≤ _
      simp [A,raw,real_inner_self_eq_norm_sq,real_inner_smul_right]
      change m*(‖x‖^2+‖y‖^2) ≤ m*‖x‖^2+ConeBudget.energy G y ∧
        m*‖x‖^2+ConeBudget.energy G y ≤ M*(‖x‖^2+‖y‖^2)
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg ‖x‖)]
    refine ⟨A,0,G,0,hb,hA,hG.symm,?_,?_⟩
    · intro u v; simp
    · simp [schur]

end
end QuotientMetric
