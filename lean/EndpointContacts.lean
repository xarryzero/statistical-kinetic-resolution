import ExponentialConfluence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Finset Set Filter
noncomputable section
namespace EndpointContacts
open ExponentialConfluence

/-- Number of prescribed derivative conditions, including their multiplicities. -/
theorem count_conditions (S : Finset ℝ) (m : ℝ → ℕ) :
    (jetConditions S m).card = ∑ y ∈ S, m y := by
  classical
  unfold jetConditions
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b he
    exact congrArg (fun q : ℝ ×ₗ ℕ => (ofLex q).2) he
  · intro y _ z _ hyz
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hb
    exact hyz (congrArg (fun q : ℝ ×ₗ ℕ => (ofLex q).1) h).symm

/-- A constant plus n exponentials can have at most n specified finite zeros,
counted with their actual assigned orders. With zero constant one additional
contact is allowed at infinity and consumes one unit of this same budget.
The variable in the jet sum is minus the physical rate. -/
theorem finite_and_infinite {n : ℕ} {t : Fin (n+1) → ℝ} (ht : StrictMono t)
    (w : Fin (n+1) → ℝ) (hw : ∃ i, w i ≠ 0) (S : Finset ℝ) (m : ℝ → ℕ)
    (hz : ∀ y ∈ S, ∀ j < m y,
      ∑ k, w k*(t k)^j*Real.exp (t k*y)=0) :
    (∑ y ∈ S, m y) + (if w 0 = 0 then 1 else 0) ≤ n := by
  classical
  by_cases h : w 0 = 0
  · obtain ⟨i,hi⟩ := hw
    have neigh : ∃ i : Fin n, w i.succ ≠ 0 := by
      by_contra! contra
      exact hi (Fin.cases h contra i)
    have hh := total_jet_count (n:=n) (t:=fun j => t j.succ)
      (fun _ _ hl => ht (Fin.succ_lt_succ_iff.mpr hl)) (fun j => w j.succ) neigh S m (by
        intro y hy k hk
        have hz' := hz y hy k hk
        simpa [Fin.sum_univ_succ,h] using hz')
    rw [count_conditions] at hh
    simp [h]; omega
  · have hh := total_jet_count ht w hw S m hz
    rw [count_conditions] at hh
    simpa [h] using Nat.le_of_lt_succ hh

/-- Exact coordinate identification of the fast-rate endpoint. -/
theorem limit_at_infinity {n : ℕ} {t : Fin (n+1) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (w : Fin (n+1) → ℝ) :
    Tendsto (fun k : ℝ => ∑ i, w i * Real.exp (-(t i)*k)) atTop (nhds (w 0)) := by
  rw [show w 0 = ∑ i : Fin (n+1), (if i=0 then w 0 else 0) by simp]
  apply tendsto_finset_sum
  intro i _
  by_cases hi : i=0
  · subst i
    simp [h0]
  · have ht' : 0 < t i := h0 ▸ ht (Fin.pos_iff_ne_zero.mpr hi)
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ht'))
    simpa [hi, Function.comp_def] using (tendsto_const_nhds (x:=w i)).mul he

/-- The matrix of confluently sampled exponential measurements at a monotone
list of finite sites. Repetitions encode increasing derivative orders. -/
def collocation {n : ℕ} (t z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (t j)^(localOrder z i) * Real.exp (t j*z i)

theorem collocation_det_ne_zero {n : ℕ} {t z : Fin n → ℝ}
    (ht : StrictMono t) (hz : Monotone z) :
    (collocation t z).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  apply (hermiteRows_bijective ht hz).1
  ext i
  have hh := congrFun hab i
  simpa [Matrix.mulVec, dotProduct, collocation, hermiteRows, mul_comm, mul_assoc, mul_left_comm] using hh

end EndpointContacts