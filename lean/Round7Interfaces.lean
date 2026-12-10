import ClusterRecovery
import CompanionSupport

open Finset Polynomial ClusterCardinal
open scoped BigOperators

noncomputable section

namespace Round7Interfaces

/-- The recovery construction can prescribe the lower moments exactly at the
target collision scale. The query mass is at least the requested mass; the
leading moment receives the explicit positive slack. -/
theorem exact_lower_moment_recovery (r : ℕ) (hr : 0 < r) (lo hi B : ℝ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∃ R A H₀ : ℝ, 1 ≤ R ∧ 0 < A ∧ 0 < H₀ ∧
      ∀ (x w : Fin r → ℝ) (z H β : ℝ) (u : Fin (2*r+1) → ℝ),
      Function.Injective x → (∀ i, z ≠ x i) → (∀ i, 0 < w i) →
      (∑ i, w i) = 1 → 0 < H → H ≤ H₀ → |z| ≤ H →
      (∀ i, |x i| ≤ H) → lo ≤ β → β ≤ hi →
      u 0 = 0 → (∀ j, |u j| ≤ B) →
      ∃ (v pw : Fin (r+1) → ℝ) (a : Fin (r+1)),
        Function.Injective v ∧ v a = z ∧ (∀ j, 0 < pw j) ∧
        (∑ j, pw j) = 1 ∧ (∀ j, |v j| ≤ R*H) ∧
        massScale x w z * profile β ≤ pw a ∧
        (∀ j : Fin (2*r+1), j ≠ Fin.last (2*r) →
          (∑ i, pw i * v i ^ j.val) =
            (∑ i, w i * x i ^ j.val) + gapScale x w z * β * u j) ∧
        (∑ i, pw i * v i ^ (2*r)) =
          (∑ i, w i * x i ^ (2*r)) + gapScale x w z * (β + A*H) := by
  obtain ⟨R, A, H₀, hR, hA, hH₀, recover⟩ :=
    ClusterRecovery.forcedMomentRecovery r hr lo hi (max 1 B) hlo hhi
      (zero_le_one.trans (le_max_left _ _))
  refine ⟨R, A, H₀, hR, hA, hH₀, ?_⟩
  intro x w z H β u hx hz hw hsum hH hsmall hzH hxH hb hbi hu₀ hu
  let θ := β + A*H
  have hp : 0 < β := hlo.trans_le hb
  have hθ : 0 < θ := add_pos hp (mul_pos hA hH)
  have hrat : 0 ≤ β/θ := div_nonneg hp.le hθ.le
  have hrat₁ : β/θ ≤ 1 := (div_le_one hθ).2 (le_add_of_nonneg_right (mul_nonneg hA.le hH.le))
  let vshift (j : Fin (2*r+1)) := if j = Fin.last (2*r) then 1 else (β/θ)*u j
  have h0last : (0 : Fin (2*r+1)) ≠ Fin.last (2*r) := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  have hshift0 : vshift 0 = 0 := by simp [vshift, h0last, hu₀]
  have hshiftM : vshift (Fin.last (2*r)) = 1 := by simp [vshift]
  have hbnd (j) : |vshift j| ≤ max 1 B := by
    by_cases h : j = Fin.last (2*r)
    · simp [vshift, h]
    · rw [show vshift j = (β/θ)*u j by simp [vshift, h], abs_mul, abs_of_nonneg hrat]
      exact ((mul_le_mul_of_nonneg_right hrat₁ (abs_nonneg (u j))).trans_eq
        (one_mul _)).trans ((hu j).trans (le_max_right _ _))
  obtain ⟨v, pw, a, hv, hva, hwp, hws, hrad, hmass, hmom⟩ :=
    recover x w z H β vshift hx hz hw hsum hH hsmall hzH hxH hb hbi
      hshift0 hshiftM hbnd
  refine ⟨v, pw, a, hv, hva, hwp, hws, hrad, hmass, ?_, ?_⟩
  · intro j hj
    rw [hmom j, show vshift j = (β/θ)*u j by simp [vshift, hj]]
    change _ + gapScale x w z * θ * (β/θ*u j) = _
    rw [show gapScale x w z * θ * (β/θ*u j) =
      gapScale x w z * β * u j by field_simp [hθ.ne']; ring]
  · simpa [hshiftM] using hmom (Fin.last (2*r))

/-- Two-sided localizing-form test for the companion nodes of an exact
positive quadrature. The constants A and B are in the original rate units. -/
theorem companion_interval_iff {r : ℕ} (y w : Fin r → ℝ) (hy : Function.Injective y)
    (hw : ∀ i, 0 < w i) (A B : ℝ) :
    (∀ i, y i ∈ Set.Icc A B) ↔
      ∀ p : ℝ[X], p.natDegree < r →
        (0 ≤ ∑ i, w i * (y i - A) * (p.eval (y i))^2) ∧
        (0 ≤ ∑ i, w i * (B - y i) * (p.eval (y i))^2) := by
  constructor
  · intro h p _
    exact ⟨sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (hw i).le (sub_nonneg.mpr (h i).1)) (sq_nonneg _),
      sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (hw i).le (sub_nonneg.mpr (h i).2)) (sq_nonneg _)⟩
  · intro h i
    let p : ℝ[X] := Lagrange.basis univ y i
    have heq : p.eval (y i) = 1 := Lagrange.eval_basis_self hy.injOn (mem_univ i)
    have hne (j : Fin r) (hj : j ≠ i) : p.eval (y j) = 0 :=
      Lagrange.eval_basis_of_ne hj.symm (mem_univ j)
    have hp : p.natDegree < r := by
      dsimp [p]
      rw [Lagrange.natDegree_basis hy.injOn (mem_univ i), card_univ, Fintype.card_fin]
      have := i.isLt
      omega
    have single (s : Fin r → ℝ) :
        (∑ j, w j * s j * (p.eval (y j))^2) = w i * s i := by
      rw [sum_eq_single i]
      · simp [heq]
      · intro j _ hj
        simp [hne j hj]
      · simp
    have hb := h p hp
    rw [single (fun j => y j - A), single (fun j => B - y j)] at hb
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hb.1 (hw i)),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hb.2 (hw i))⟩

end Round7Interfaces
