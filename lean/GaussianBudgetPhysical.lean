import GaussianObserved
import GaussianQuantile
open Set MeasureTheory GaussianObserved GaussianQuantile
noncomputable section
namespace GaussianBudgetPhysical
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The integer design decision with user-specified error probabilities, for the
raw measured vector. f records the physical mean readings in whitened units. -/
theorem exact {n N : ℕ} (hN : 0<N) (W : X ≃L[ℝ] E) (bref : OrthonormalBasis (Fin (n+1)) ℝ E)
    (I : Set ℝ) (f : ℝ→E) (fm : Measurable f) {B : ℝ} (fb : ∀ x∈I,‖f x‖≤B)
    (q mass : ℝ) (m : E) (ne : (PhysicalCollision.alternatives I f q mass).Nonempty)
    (gap : 0<Metric.infDist m (PhysicalCollision.alternatives I f q mass))
    {α β : ℝ} (ap : 0<α) (bp : 0<β) (sum : α+β<1) :
    let C := PhysicalCollision.alternatives I f q mass
    let D := Metric.infDist m C
    let μ := readout W bref (1/(N:NNReal))
    IsLeast {b : ℝ | observedFeasible C μ m b b} (GaussianDecision.Phi (-(Real.sqrt N*D/2))) ∧
      (observedFeasible C μ m α β ↔ ⌈((quantile (1-α)+quantile (1-β))/D)^2⌉₊ ≤ N) := by
  obtain ⟨risk,budget⟩ := physical_average_test hN W bref _ m ne
    (PhysicalDecision.convex_alternatives I f fm fb q mass) gap
  obtain ⟨a,b,h⟩ := target_pair ap bp sum
  have eq := budget _ _ h
  rw [a,b] at eq
  exact ⟨risk,eq⟩
end GaussianBudgetPhysical