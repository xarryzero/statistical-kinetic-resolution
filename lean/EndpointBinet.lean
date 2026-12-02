import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

open scoped BigOperators Matrix
open Finset Matrix Equiv
noncomputable section
namespace EndpointBinet

variable {J N : Type*} [Fintype J] [DecidableEq J] [Fintype N]
def minorRows (A : Matrix N J ℝ) (p : J → N) : ℝ := (A.submatrix p id).det

theorem asymmetric (A B : Matrix N J ℝ) :
    (A.transpose * B).det = ∑ p : J → N, minorRows A p * ∏ i, B (p i) i := by
  classical
  calc
    _ = ∑ p : J → N, ∑ σ : Perm J, ((Perm.sign σ : ℤ) : ℝ) * ∏ i, A (p i) (σ i) * B (p i) i := by
      simp only [det_apply',mul_apply,transpose_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hdet : minorRows A p = ((A.submatrix p id).transpose).det := det_transpose _ |>.symm
      rw [hdet,det_apply',Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      simp [prod_mul_distrib, mul_assoc]

theorem reindex (A B : Matrix N J ℝ) (σ : Perm J) :
    (∑ p : J → N, minorRows A p * (((Perm.sign σ : ℤ) : ℝ) * ∏ i, B (p (σ i)) i))
    = (A.transpose*B).det := by
  classical
  rw [asymmetric]
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl N))
  intro p
  have hh := det_permute σ (A.submatrix p id)
  change _ = minorRows A (fun i => p (σ i)) * _
  change minorRows A (fun i => p (σ i)) = _ at hh
  rw [hh]; change minorRows A p * (_ * ∏ i, B (p (σ i)) i) = _ * minorRows A p * ∏ i, B (p (σ i)) i
  ring

/-- Symmetrized rectangular Cauchy–Binet. Repeated-row terms are zero, and
each row subset contributes its product once per permutation. -/
theorem cauchy_binet (A B : Matrix N J ℝ) :
    (∑ p : J → N, minorRows A p * minorRows B p)
      = (Fintype.card (Perm J) : ℝ) * (A.transpose * B).det := by
  classical
  unfold minorRows
  conv_lhs => arg 2; intro p; rhs; rw [det_apply']
  simp only [submatrix_apply, id_eq, Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _σ : Perm J, (A.transpose*B).det := by
      apply sum_congr rfl
      intro σ _
      exact reindex A B σ
    _ = _ := by simp

theorem positive_mixed_gram (A B : Matrix N J ℝ)
    (h : ∀ p : J → N, Function.Injective p → 0 < minorRows A p * minorRows B p)
    (hex : ∃ p : J → N, Function.Injective p) : 0 < (A.transpose * B).det := by
  classical
  have hn (p : J → N) : 0 ≤ minorRows A p * minorRows B p := by
    by_cases hi : Function.Injective p
    · exact (h p hi).le
    · obtain ⟨i,j,he,hn⟩ : ∃ i j, p i=p j ∧ i≠j := by simpa [Function.Injective] using hi
      have hh : minorRows A p = 0 := det_zero_of_row_eq hn (by ext k; simp [he])
      simp [hh]
  obtain ⟨p,hp⟩ := hex
  have hh := sum_pos' (fun i (_ : i ∈ univ) => hn i) ⟨p,mem_univ p,h p hp⟩
  rw [cauchy_binet] at hh
  exact pos_of_mul_pos_right hh (Nat.cast_nonneg _)

end EndpointBinet
