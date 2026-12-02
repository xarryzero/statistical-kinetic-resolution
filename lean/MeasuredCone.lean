import NormConeDual
import Mathlib.Analysis.Normed.Module.Convex
open Set Metric
namespace MeasuredCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

inductive SumCone (S : Set E) : E → Prop
  | zero : SumCone S 0
  | gen {x} (hx : x ∈ S) : SumCone S x
  | add {x y} (hx : SumCone S x) (hy : SumCone S y) : SumCone S (x+y)
  | scale {x} (a : ℝ) (ha : 0 ≤ a) (hx : SumCone S x) : SumCone S (a • x)

def closedCone (S : Set E) := closure {x | SumCone S x}

omit [ProperSpace E] in
theorem cone_positive {S : Set E} (f : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ x ∈ closedCone S, 0 ≤ f x := by
  apply closure_minimal _ (isClosed_le continuous_const f.continuous)
  intro x hx
  induction hx with
  | zero => simp
  | gen h => exact hf _ h
  | add _ _ h₁ h₂ => simpa using add_nonneg h₁ h₂
  | scale a ha _ ih => simpa [smul_eq_mul] using mul_nonneg ha ih

/-- Include the entire nuisance subspace among the generators. This computes the
quotient distance in the raw data norm and directly returns a measured certificate. -/
theorem measured_duality (N : Submodule ℝ E) (S : Set E) (v : E)
    (u : E →L[ℝ] ℝ) (huN : ∀ x ∈ N, u x = 0) (huS : ∀ x ∈ S, 0 ≤ u x)
    (huv : 0 < u v) :
    let T := closedCone ((N : Set E) ∪ S)
    ∃ (w : E) (b : E →L[ℝ] ℝ), w ∈ T ∧ 0 < infDist (-v) T ∧
      ‖v+w‖ = infDist (-v) T ∧ ‖b‖ = 1 ∧ b v = infDist (-v) T ∧ b w = 0 ∧
      (∀ x ∈ N, b x = 0) ∧ (∀ x ∈ S, 0 ≤ b x) ∧
      (∀ b' : E →L[ℝ] ℝ, ‖b'‖ ≤ 1 → (∀ x ∈ N, b' x=0) →
         (∀ x ∈ S, 0 ≤ b' x) → b' v ≤ b v) := by
  let D := (N : Set E) ∪ S
  let T := closedCone D
  have onD (g : E →L[ℝ] ℝ) (gn : ∀ x ∈ N, g x=0) (gs : ∀ x ∈ S, 0 ≤ g x) :
      ∀ x ∈ D, 0 ≤ g x := by
    intro x hx
    rcases hx with h|h
    · exact (gn x h).ge
    · exact gs _ h
  have outside : -v ∉ T := by
    intro h
    have hh := cone_positive u (onD u huN huS) _ h
    rw [map_neg] at hh; linarith
  have conv : Convex ℝ {x | SumCone D x} := by
    intro x hx y hy a b ha hb _
    exact SumCone.add (SumCone.scale a ha hx) (SumCone.scale b hb hy)
  have scl (a : ℝ) (ha : 0 ≤ a) (x : E) (hx : x ∈ T) : a • x ∈ T :=
    map_mem_closure (continuous_id'.const_smul a) hx (fun _ hh => SumCone.scale a ha hh)
  obtain ⟨w,b,hw,hd,he,hn,hv,zw,good⟩ := NormConeDual.attained isClosed_closure conv.closure
    (subset_closure (SumCone.zero : SumCone D 0)) scl v outside
  have gen (x) (h : x ∈ D) : x ∈ T := subset_closure (SumCone.gen h)
  refine ⟨w,b,hw,hd,he,hn,hv,zw,?_,?_,?_⟩
  · intro x hx
    have h := good _ (gen _ (Or.inl hx))
    have h' := good _ (gen _ (Or.inl (N.neg_mem hx)))
    rw [map_neg] at h'
    linarith
  · intro x hx
    exact good _ (gen _ (Or.inr hx))
  · intro f normf fn fs
    have pos := cone_positive f (onD f fn fs) w hw
    have hb := f.le_opNorm (v+w)
    rw [Real.norm_eq_abs, map_add] at hb
    have hh := (le_abs_self (f v+f w)).trans hb
    have h2 := mul_le_mul_of_nonneg_right normf (norm_nonneg (v+w))
    rw [one_mul] at h2
    calc
      f v ≤ f v+f w := by linarith
      _ ≤ ‖v+w‖ := hh.trans h2
      _ = b v := he.trans hv.symm
end MeasuredCone
