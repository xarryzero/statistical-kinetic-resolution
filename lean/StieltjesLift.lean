import StieltjesMoments
import ClusterRealNodes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Polynomial Finset
open scoped BigOperators
noncomputable section
namespace StieltjesLift
open StieltjesMoments

def cornerL {r m : ℕ} (x w : Fin r → ℝ) (p a : Fin m → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := (∑ i, (w i/(den p).eval (x i))*f.eval (x i)) + ∑ j, a j * f.eval (p j)
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]; ring
  map_smul' c f := by simp [Finset.mul_sum,mul_add,smul_eq_mul,mul_left_comm]

def comp {m : ℕ} (p : Fin m → ℝ) (j : Fin m) := Lagrange.nodal (univ.erase j) p

theorem den_pos {m : ℕ} {p : Fin m → ℝ} (h : ∀ i, p i < 0) {y : ℝ} (hy : 0 ≤ y) :
    0 < (den p).eval y := by
  simp only [den,Lagrange.eval_nodal]
  exact prod_pos fun i _ => sub_pos.mpr ((h i).trans_le hy)

theorem eval_comp {m : ℕ} (p : Fin m → ℝ) (j : Fin m) {y : ℝ} (hy : y ≠ p j) :
    (comp p j).eval y = (den p).eval y/(y-p j) := by
  apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
  rw [den,Lagrange.nodal_eq_mul_nodal_erase (i:=j) (mem_univ _)]
  simp [comp,mul_comm]

/-- Any exact real-line corner quadrature with physical nodes lifts to a
normalized positive probability vector with the exact signed raw corner. -/
theorem physical_lift {m r s : ℕ} (p : Fin m → ℝ) (hn : ∀ j, p j < 0)
    (x w : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∑ i, w i = 1)
    (a : Fin m → ℝ) (y q : Fin s → ℝ) (hy : ∀ i, 0 ≤ y i) (hq : ∀ i, 0 < q i)
    (exactness : ∀ f : ℝ[X], f.natDegree ≤ m →
      cornerL x w p a f = ∑ i, q i*f.eval (y i)) :
    let mass := fun i => q i*(den p).eval (y i)
    (∀ i, 0 < mass i) ∧ ∑ i, mass i = 1 ∧
    ∀ j, ∑ i, mass i /(y i-p j) =
      (∑ i, w i /(x i-p j)) + a j * (comp p j).eval (p j) := by
  dsimp only
  refine ⟨fun i => mul_pos (hq i) (den_pos hn (hy i)),?_,?_⟩
  · rw [← exactness _ (by simp [den,Lagrange.natDegree_nodal])]
    change (∑ i, w i/(den p).eval (x i)*(den p).eval (x i)) + _ = _
    have hpole (j) : (den p).eval (p j)=0 := Lagrange.eval_nodal_at_node (mem_univ _)
    simp_rw [hpole,mul_zero,sum_const_zero,add_zero]
    rw [← hw]; apply sum_congr rfl; intro i _; exact div_mul_cancel₀ _ (den_pos hn (hx i)).ne'
  · intro j
    have e := exactness (comp p j) (by simp [comp,Lagrange.natDegree_nodal])
    have oth : (∑ k, a k * (comp p j).eval (p k)) = a j * (comp p j).eval (p j) := by
      apply sum_eq_single j
      · intro k _ hk
        rw [comp,Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hk,mem_univ _⟩),mul_zero]
      · simp
    change (∑ i, w i/(den p).eval (x i)*(comp p j).eval (x i)) + _ = _ at e
    rw [oth] at e
    simp_rw [eval_comp p j (ne_of_gt ((hn j).trans_le (hx _)))] at e
    simp_rw [eval_comp p j (ne_of_gt ((hn j).trans_le (hy _)))] at e
    convert e.symm using 1
    · apply sum_congr rfl; intro i _; ring
    · congr 1
      apply sum_congr rfl; intro i _
      field_simp [(den_pos hn (hx i)).ne',sub_ne_zero.mpr (ne_of_gt ((hn j).trans_le (hx i)))]

/-- Strict positivity follows from r positive reference sites and one active
negative pole. Other widths may vanish. -/
theorem strict_squares {m r : ℕ} {x w : Fin r → ℝ} {p a : Fin m → ℝ}
    (hi : Function.Injective x) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i)
    (hn : ∀ j, p j < 0) (ha : ∀ j, 0 ≤ a j) (active : ∃ j, 0 < a j)
    (Q : ℝ[X]) (hQ : Q ≠ 0) (hd : Q.natDegree ≤ r) :
    0 < cornerL x w p a (Q^2) := by
  obtain ⟨j,hj⟩ := active
  let nodes : Option (Fin r) → ℝ := fun i => i.elim (p j) x
  have inj : Function.Injective nodes := by
    intro i k h
    cases i <;> cases k
    · rfl
    · rename_i k; change p j=x k at h; exfalso; linarith [hn j,hx k]
    · rename_i i; change x i=p j at h; exfalso; linarith [hn j,hx i]
    · exact congrArg some (hi h)
  have hit : ∃ i, Q.eval (nodes i) ≠ 0 := by
    by_contra! hall
    exact hQ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q inj hall (by simp; omega))
  change 0 < (∑ i, w i/(den p).eval (x i)*(Q^2).eval (x i)) + ∑ k, a k*(Q^2).eval (p k)
  simp only [eval_pow]
  have wp (i) := div_pos (hw i) (den_pos hn (hx i))
  obtain ⟨i,hh⟩ := hit
  cases i with
  | none =>
    apply add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => mul_nonneg (wp i).le (sq_nonneg _))
    exact sum_pos' (fun k _ => mul_nonneg (ha k) (sq_nonneg _))
      ⟨j,mem_univ _,mul_pos hj (sq_pos_of_ne_zero hh)⟩
  | some i =>
    apply add_pos_of_pos_of_nonneg _ (sum_nonneg fun k _ => mul_nonneg (ha k) (sq_nonneg _))
    exact sum_pos' (fun i _ => mul_nonneg (wp i).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (wp i) (sq_pos_of_ne_zero hh)⟩
end StieltjesLift
