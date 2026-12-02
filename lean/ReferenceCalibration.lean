import GaussianReplication
import GaussianCoordinates
import Mathlib.Data.Fin.VecNotation
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ReferenceCalibration

/-- Difference of independent experimental and calibration means in any fixed
real reading direction. Substitution of v/N and v₀/N₀ gives the design budget. -/
theorem independent (m m₀ : ℝ) (v v₀ : NNReal) :
    (Measure.pi fun i : Fin 2 => gaussianReal (![m,m₀] i) (![v,v₀] i)).map
        (fun x => x 0-x 1) = gaussianReal (m-m₀) (v+v₀) := by
  have h := GaussianReplication.linear_normal (n:=2) ![m,m₀] ![1,-1] ![v,v₀]
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using h

/-- Unknown reference and alternative intersecting at one observed distribution:
a simultaneous pair of guaranteed errors cannot sum to less than one. -/
theorem overlap {n : ℕ} {X : Type*} {A B : Set X} {g : X → ℝ × GaussianCoordinates.V n}
    {α β : ℝ} {y : X} (hy : y∈A) (hz : y∈B)
    (T : GaussianExperiment.Test (GaussianCoordinates.V n))
    (first : ∀ x∈A, GaussianCoordinates.prob T.p (g x) ≤ α)
    (second : ∀ x∈B, GaussianCoordinates.prob (fun u => 1-T.p u) (g x) ≤ β) :
    1 ≤ α+β := by
  have h := first y hy
  have k := second y hz
  rw [GaussianCoordinates.complement] at k
  linarith
end ReferenceCalibration