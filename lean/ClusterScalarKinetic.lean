import ClusterScalarFinite
import Mathlib.Analysis.SpecialFunctions.Exp
open Finset Set Polynomial
open scoped BigOperators
noncomputable section
namespace ClusterScalarKinetic
open ClusterScalarAllocation ClusterScalarMenu ClusterScalarFinite
variable {I : Type*} [Fintype I] [DecidableEq I]

def h (c : ℝ) (t σ : I→ℝ) (i : I) := Real.exp (-c*t i)*t i/σ i
def regression (m : ℕ) (c : ℝ) (t σ p : I→ℝ) :=
  Real.sqrt (sInf (weightedValues m t (h c t σ) p))/((m+1).factorial:ℝ)

/-- Raw independently read exponential channels. The denominator includes the
top derivative factorial as in the kinetic collision coefficient. -/
theorem finiteMenu {m : ℕ} (c : ℝ) (t σ : I→ℝ) (ht : Function.Injective t)
    (tp : ∀i,0<t i) (sp : ∀i,0<σ i)
    (enough : ∃pick : Fin (m+1)→I,Function.Injective pick) :
    ∃pick : Fin (m+1)→I,Function.Injective pick ∧
      (∀q : Fin (m+1)→I,Function.Injective q → cost t (h c t σ) pick ≤ cost t (h c t σ) q) ∧
      let a := extractor (t ∘ pick) (h c t σ ∘ pick)
      let T := cost t (h c t σ) pick
      let π := allocate pick (fun i=>|a i|/T)
      (∀i,0≤π i) ∧ ∑i,π i=1 ∧
      regression m c t σ π=(((m+1).factorial:ℝ)*T)⁻¹ ∧
      ∀q : I→ℝ,(∀i,0≤q i) → (∑i,q i)=1 → regression m c t σ q ≤ regression m c t σ π := by
  have hp (i) : 0<h c t σ i := div_pos (mul_pos (Real.exp_pos _) (tp i)) (sp i)
  obtain ⟨p,ip,best,pp,ps,exactp,allp⟩:=optimal t (h c t σ) ht hp enough
  let T := cost t (h c t σ) p
  let a := extractor (t ∘ p) (h c t σ ∘ p)
  let π := allocate p (fun i=>|a i|/T)
  have pos : 0<T := sum_pos (fun i _=>abs_pos.mpr (inv_ne_zero (mul_ne_zero (hp _).ne'
      (ClusterCardinal.slope_ne_zero (ht.comp ip) i)))) univ_nonempty
  have eq : T⁻¹^2=sInf (weightedValues m t (h c t σ) π) := exactp.csInf_eq.symm
  refine ⟨p,ip,best,pp,ps,?_,?_⟩
  · change Real.sqrt (sInf (weightedValues m t (h c t σ) π))/_=_
    rw [←eq,Real.sqrt_sq (inv_nonneg.mpr pos.le)]
    simp [div_eq_mul_inv,T]
  · intro q qn qs
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    exact (allp q qn qs).trans eq.le

end ClusterScalarKinetic
