import ECTCounterexample
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

open Polynomial Finset
noncomputable section
namespace ECTBasis

def mode : Fin 4→ℝ[X] := ![1,X,X^2,X^2+C 6*X^3]
def p (c : Fin 4→ℝ) := ∑ i, C (c i)*mode i

theorem channels (y : ℝ) :
    (mode 0).eval y=1 ∧ ECTCounterexample.f y =
      ECTCounterexample.triple ((mode 1).eval y) ((mode 2).eval y) ((mode 3).eval y) := by
  simp [mode,ECTCounterexample.coordinates]

theorem representation (c : Fin 4→ℝ) (y : ℝ) :
    (p c).eval y = c 0+c 1*y+c 2*y^2+c 3*(y^2+6*y^3) := by
  simp [p,Fin.sum_univ_four,mode]

theorem faithful (c : Fin 4→ℝ) (h : p c=0) : ∀ i,c i=0 := by
  have aux (y : ℝ) : c 0+c 1*y+c 2*y^2+c 3*(y^2+6*y^3)=0 := by
    rw [←representation,h];simp
  have h0 := aux 0
  have h1 := aux 1
  have hm := aux (-1)
  have h2 := aux 2
  norm_num at h0 h1 hm h2
  intro i;fin_cases i <;> dsimp <;> linarith

theorem degree_bound (i : Fin 4) : (mode i).natDegree ≤ i.val := by
  fin_cases i
  · simp [mode]
  · simp [mode]
  · simp [mode]
  · change ((X:ℝ[X])^2+C 6*X^3).natDegree≤3
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_X_pow];decide
    · exact natDegree_C_mul_X_pow_le _ _

/-- Each nonzero combination of the first d+1 channels (including the constant)
has at most d real zeros, counted with multiplicity; the estimate holds on the whole line. -/
theorem initial_zero_count (d : ℕ) (c : Fin 4→ℝ) (keep : ∀i:Fin 4,d < i.val→c i=0)
    (nz : ∃i,c i≠0) : p c≠0 ∧ (p c).roots.card≤d := by
  refine ⟨fun h=>by obtain ⟨i,hi⟩:=nz;exact hi (faithful c h i),?_⟩
  apply (card_roots' _).trans
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases hi : i.val≤d
  · exact ((natDegree_C_mul_le _ _).trans (degree_bound i)).trans hi
  · simp [keep i (by omega)]
end ECTBasis
