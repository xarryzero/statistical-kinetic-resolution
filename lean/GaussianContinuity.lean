import GaussianDecision
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace GaussianContinuity

/-- Scheffe convergence, written at the density level for common dominating measure. -/
theorem l1 {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℕ → X → ℝ) (q : X → ℝ)
    (hi : ∀ n, Integrable (p n) μ) (qi : Integrable q μ)
    (hp : ∀ n x, 0 ≤ p n x) (hq : ∀ x, 0 ≤ q x)
    (mass : ∀ n, ∫ x, p n x ∂μ = ∫ x, q x ∂μ)
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop (𝓝 (q x))) :
    Tendsto (fun n => ∫ x, |p n x - q x| ∂μ) atTop (𝓝 0) := by
  let g := fun n x => min (p n x) (q x)
  have meas (n) : AEStronglyMeasurable (g n) μ := (hi n).1.inf qi.1
  have bound (n x) : ‖g n x‖ ≤ q x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp n x) (hq x))]
    exact min_le_right _ _
  have gi n : Integrable (g n) μ := qi.mono' (meas n) (ae_of_all _ (bound n))
  have lim : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, q x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence q meas qi (fun n => ae_of_all _ (bound n))
    filter_upwards [conv] with x hx
    simpa [g] using hx.min (tendsto_const_nhds (x := q x))
  have eq (n) : (∫ x, |p n x-q x| ∂μ) = (∫ x,q x ∂μ)+(∫ x,q x ∂μ)-2*(∫ x,g n x ∂μ) := by
    have pw (x) : |p n x-q x| = p n x+q x-2*g n x := by
      rcases le_total (p n x) (q x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),show g n x=p n x from min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),show g n x=q x from min_eq_right h]; ring
    simp_rw [pw]
    have I : Integrable (fun x => p n x + q x) μ := (hi n).add qi
    rw [integral_sub I ((gi n).const_mul 2),integral_add (hi n) qi,integral_const_mul,mass]
  simp_rw [eq]
  convert tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2:ℝ))).mul lim) using 1
  ring_nf

def pdf {n : ℕ} (m x : Fin n → ℝ) := ∏ i, gaussianPDFReal (m i) 1 (x i)

theorem pdf_int {n : ℕ} (m : Fin n → ℝ) : Integrable (pdf m) :=
  Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) 1)

theorem pdf_mass {n : ℕ} (m : Fin n → ℝ) : ∫ x, pdf m x = 1 := by
  unfold pdf
  rw [integral_fintype_prod_eq_prod (Fin n) (fun i x => gaussianPDFReal (m i) 1 x)]
  simp [integral_gaussianPDFReal_eq_one _ (one_ne_zero : (1:NNReal) ≠ 0)]

theorem translate_l1 {n : ℕ} {m : ℕ → Fin n → ℝ} {c : Fin n → ℝ}
    (h : Tendsto m atTop (𝓝 c)) :
    Tendsto (fun j => ∫ x, |pdf (m j) x-pdf c x|) atTop (𝓝 0) := by
  apply l1 volume _ _ (fun j => pdf_int (m j)) (pdf_int c)
    (fun j x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))
    (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))
    (fun j => by rw [pdf_mass,pdf_mass])
  apply ae_of_all; intro x
  apply ContinuousAt.tendsto _ |>.comp h
  apply Continuous.continuousAt
  unfold pdf gaussianPDFReal
  fun_prop

/-- Arbitrary measurable randomized decisions are continuous in the raw Gaussian mean.
Taking the supremum of type-II errors therefore commutes with closing the physical alternative. -/
theorem continuous_error {n : ℕ} (f : (Fin n → ℝ) → ℝ) (mf : Measurable f)
    (hf : ∀ x, f x ∈ Icc 0 1) : Continuous (fun m => ∫ x, f x * pdf m x) := by
  rw [continuous_iff_continuousAt]; intro c
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro m hm
  have hi (a : Fin n → ℝ) : Integrable (fun x => f x * pdf a x) :=
    (pdf_int a).bdd_mul' mf.aestronglyMeasurable (c := 1) (ae_of_all _ (fun x => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2))
  have bd (j : ℕ) : |(∫ x, f x * pdf (m j) x)-(∫ x, f x * pdf c x)| ≤
      ∫ x, |pdf (m j) x-pdf c x| := by
    rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono ((hi _ |>.sub (hi _)).norm) ((pdf_int _ |>.sub (pdf_int _)).abs)
    intro x
    simp only [Pi.sub_apply,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (hf x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf x).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := (Metric.tendsto_nhds.mp (translate_l1 hm) ε hε)
  filter_upwards [H] with j hj
  rw [Real.dist_eq] at hj ⊢
  exact (bd j).trans_lt ((le_abs_self _).trans_lt (by simpa using hj))

theorem closure_errors {n : ℕ} (S : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (mf : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) (b : ℝ) :
    (∀ m ∈ S, (∫ x, f x * pdf m x) ≤ b) ↔
      (∀ m ∈ closure S, (∫ x, f x * pdf m x) ≤ b) := by
  constructor
  · intro h
    exact closure_minimal h (isClosed_le (continuous_error f mf hf) continuous_const)
  · intro h m hm; exact h m (subset_closure hm)
end GaussianContinuity
