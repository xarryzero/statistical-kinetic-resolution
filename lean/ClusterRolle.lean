import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-! Selected MIT-licensed proofs from Kaizhe Zhang, kinetic-rate-resolution v1.0.0, ExponentialZeros.lean. Namespaces adapted for this private collaboration. -/
open Set Finset
open scoped BigOperators
noncomputable section
namespace ClusterRolle

theorem rolle_nodes {n : ℕ} (f f' : ℝ → ℝ)
    (h : ∀ x, HasDerivAt f (f' x) x) (t : Fin (n+1) → ℝ)
    (ht : StrictMono t) (hz : ∀ i, f (t i) = 0) :
    ∃ s : Fin n → ℝ, StrictMono s ∧ (∀ i, f' (s i) = 0) ∧
      ∀ i, t i.castSucc < s i ∧ s i < t i.succ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have ex (i : Fin n) :=
    exists_hasDerivAt_eq_zero (ht i.castSucc_lt_succ) hc.continuousOn
      ((hz i.castSucc).trans (hz i.succ).symm) (fun x _ => h x)
  choose s hi hs using ex
  refine ⟨s, fun i j hij => ?_, hs, hi⟩
  exact lt_of_lt_of_le (hi i).2 ((ht.monotone (show i.succ ≤ j.castSucc from hij)).trans (hi j).1.le)

end ClusterRolle
