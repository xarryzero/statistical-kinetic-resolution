import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Polynomial Finset
noncomputable section
namespace CompanionSupport
/-- Residual localizing quadratic form after a positive real quadrature.
Allowing negative companion sites before the test is essential. -/
def shifted {r : ℕ} (y w : Fin r → ℝ) (p : ℝ[X]) :=
  ∑ i, w i * y i * (p.eval (y i))^2

theorem cardinal_test {r : ℕ} (y w : Fin r → ℝ) (hy : Function.Injective y) (i : Fin r) :
    shifted y w (Lagrange.basis univ y i) = w i * y i := by
  unfold shifted
  rw [sum_eq_single i]
  · simp [Lagrange.eval_basis_self hy.injOn (mem_univ i)]
  · intro j _ hn
    simp [Lagrange.eval_basis_of_ne hn.symm (mem_univ j)]
  · simp

theorem positive_support_iff {r : ℕ} (y w : Fin r → ℝ) (hy : Function.Injective y)
    (hw : ∀ i, 0 < w i) :
    (∀ i, 0 < y i) ↔ (∀ p : ℝ[X], p ≠ 0 → p.natDegree < r → 0 < shifted y w p) := by
  constructor
  · intro h p hp hd
    have hex : ∃ i, p.eval (y i) ≠ 0 := by
      by_contra! nh
      exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hy nh (by simpa using hd))
    obtain ⟨i,hi⟩ := hex
    exact sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hw j).le (h j).le) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (mul_pos (hw _) (h _)) (sq_pos_of_ne_zero hi)⟩
  · intro h i
    let p := Lagrange.basis univ y i
    have he : p.eval (y i) = 1 := Lagrange.eval_basis_self hy.injOn (mem_univ i)
    have hp : p ≠ 0 := by intro hz; simp [hz] at he
    have hd : p.natDegree < r := by
      dsimp [p]; rw [Lagrange.natDegree_basis hy.injOn (mem_univ i),card_univ,Fintype.card_fin]
      have := i.isLt; omega
    have hh := h p hp hd
    rw [show shifted y w p = _ from cardinal_test y w hy i] at hh
    exact pos_of_mul_pos_right hh (hw i).le

theorem nonnegative_support_iff {r : ℕ} (y w : Fin r → ℝ) (hy : Function.Injective y)
    (hw : ∀ i, 0 < w i) :
    (∀ i, 0 ≤ y i) ↔ (∀ p : ℝ[X], p.natDegree < r → 0 ≤ shifted y w p) := by
  constructor
  · intro h p _
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i).le (h i)) (sq_nonneg _)
  · intro h i
    have hd : (Lagrange.basis univ y i).natDegree < r := by
      rw [Lagrange.natDegree_basis hy.injOn (mem_univ i),card_univ,Fintype.card_fin]
      have := i.isLt; omega
    have hh := h _ hd
    rw [cardinal_test y w hy i] at hh
    exact nonneg_of_mul_nonneg_right hh (hw i)

end CompanionSupport
