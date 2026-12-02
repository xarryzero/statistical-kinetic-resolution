import GaussianContinuity
open Set MeasureTheory ProbabilityTheory Complex
open scoped BigOperators
noncomputable section
namespace GaussianReplication

/-- Factorization for real-valued independent readings with specified marginal probability laws. -/
theorem product_integral {n : ℕ} (ρ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    (f : Fin n → ℝ → ℂ) :
    ∫ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi ρ = ∏ i, ∫ y, f i y ∂ρ i := by
  let m : ∀ _ : Fin n, MeasureSpace ℝ := fun i => ⟨ρ i⟩
  have sig : ∀ i : Fin n, SigmaFinite (@volume ℝ (m i)) := fun i => inferInstanceAs (SigmaFinite (ρ i))
  exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ) f m sig

/-- A normalized sum of N independent readings, including heterogeneous means and variances. -/
theorem linear_normal {n : ℕ} (μ c : Fin n → ℝ) (v : Fin n → NNReal) :
    (Measure.pi (fun i => gaussianReal (μ i) (v i))).map (fun x => ∑ i, c i*x i) =
      gaussianReal (∑ i, c i*μ i) (∑ i, ⟨(c i)^2,sq_nonneg _⟩*v i) := by
  let ρ := fun i => gaussianReal (μ i) (v i)
  have hm : Measurable (fun x : Fin n → ℝ => ∑ i, c i*x i) := by fun_prop
  letI : IsProbabilityMeasure ((Measure.pi ρ).map (fun x => ∑ i, c i*x i)) := isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  have cf : Continuous (fun x : ℝ => cexp (↑t*↑x*I)) := by fun_prop
  rw [charFun_apply_real,integral_map hm.aemeasurable cf.aestronglyMeasurable,
    charFun_gaussianReal]
  have eq (x : Fin n → ℝ) :
      cexp (↑t * ↑(∑ i, c i*x i) * I) = ∏ i, cexp (↑(t*c i) * ↑(x i) * I) := by
    rw [←Complex.exp_sum]
    congr 1; push_cast; simp only [Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl
    intro i _; ring
  simp_rw [eq]
  rw [product_integral (fun i => gaussianReal (μ i) (v i)) (fun i (x : ℝ) => cexp (↑(t*c i)*↑x*I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1; push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem average {n : ℕ} (hn : 0 < n) (μ : ℝ) (v : NNReal) :
    (Measure.pi (fun _ : Fin n => gaussianReal μ v)).map (fun x => ∑ i, (n:ℝ)⁻¹*x i) =
      gaussianReal μ (v/n) := by
  rw [linear_normal]
  congr 1
  · simp [nsmul_eq_mul,←mul_assoc, Nat.ne_of_gt hn]
  · apply NNReal.eq
    simp [nsmul_eq_mul,NNReal.coe_div,←mul_assoc, sq,Nat.ne_of_gt hn, div_eq_inv_mul]
end GaussianReplication
