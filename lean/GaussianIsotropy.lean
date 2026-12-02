import GaussianReplication
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace BigOperators
noncomputable section
namespace GaussianIsotropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def synthesis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : Fin n → ℝ) := ∑ i, x i • b i

def law {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m : E) (v : NNReal) : Measure E :=
  (Measure.pi fun i => gaussianReal ⟪b i,m⟫_ℝ v).map (synthesis b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem syn_cont {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) : Continuous (synthesis b) := by
  unfold synthesis; fun_prop

instance {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m : E) (v : NNReal) :
    IsProbabilityMeasure (law b m v) := isProbabilityMeasure_map (syn_cont b).aemeasurable

omit [FiniteDimensional ℝ E] in
theorem projected {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m z : E) (v : NNReal) :
    (law b m v).map (fun y => ⟪y,z⟫_ℝ) =
        gaussianReal ⟪m,z⟫_ℝ (v * ⟨‖z‖^2,sq_nonneg _⟩) := by
  have funEq : (fun y => ⟪y,z⟫_ℝ) ∘ synthesis b =
      fun x => ∑ i, ⟪b i,z⟫_ℝ*x i := by
    funext x; simp [synthesis,sum_inner,real_inner_smul_left,mul_comm]
  rw [law,Measure.map_map (by fun_prop) (syn_cont b).measurable,funEq,GaussianReplication.linear_normal]
  congr 1
  · simpa only [real_inner_comm m,mul_comm] using b.sum_inner_mul_inner m z
  · apply NNReal.eq
    push_cast; rw [← Finset.sum_mul,mul_comm]
    congr 1
    simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner z

omit [FiniteDimensional ℝ E] in
theorem characteristic {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m z : E) (v : NNReal) :
    charFun (law b m v) z = cexp (↑⟪m,z⟫_ℝ * I - (v:ℝ)*‖z‖^2/2) := by
  have H := congrArg (fun ν : Measure ℝ => charFun ν 1) (projected b m z v)
  dsimp only at H
  rw [charFun_apply_real,integral_map (by fun_prop : Measurable (fun y : E => ⟪y,z⟫_ℝ)).aemeasurable
    (by exact (show Continuous (fun x : ℝ => cexp (↑(1:ℝ)*↑x*I)) by fun_prop).aestronglyMeasurable),
    charFun_gaussianReal] at H
  simpa [charFun_apply] using H

theorem basis_invariant {n j : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (b' : OrthonormalBasis (Fin j) ℝ E) (m : E) (v : NNReal) : law b m v=law b' m v := by
  apply Measure.ext_of_charFun; funext z; rw [characteristic,characteristic]

end GaussianIsotropy
