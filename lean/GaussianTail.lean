import GaussianDecision
import Mathlib.Tactic.FieldSimp

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section
namespace GaussianTail
open GaussianDecision

/-- The standard normal density at zero. -/
def K := (Real.sqrt (2 * Real.pi))⁻¹

lemma K_pos : 0 < K := by unfold K; positivity

/-- A unit interval in the tail and a Chernoff bound for the same distribution. -/
theorem bounds (a : ℝ) (ha : 0 ≤ a) :
    K * Real.exp (-(a+1)^2/2) ≤ Phi (-a) ∧ Phi (-a) ≤ Real.exp (-a^2/2) := by
  let ν := gaussianReal 0 1
  let J := Icc (-a-1) (-a)
  have mg : mgf id ν (-a) = Real.exp (a^2/2) := by
    simpa [ν] using mgf_gaussianReal (μ:=0) (v:=1) (X:=id) (p:=ν) (by simp [ν]) (-a)
  have int : Integrable (fun ω : ℝ => Real.exp (-a * id ω)) ν := by
    by_contra h
    have z : mgf id ν (-a) = 0 := integral_undef h
    exact (Real.exp_ne_zero _) (mg.symm.trans z)
  constructor
  · have mass : ν.real J = ∫ x in J, gaussianPDFReal 0 1 x := by
      dsimp only [ν]
      rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]
    have hlen : volume.real J = 1 := by
      dsimp [J]; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    calc K * Real.exp (-(a+1)^2/2) = ∫ _ in J, K * Real.exp (-(a+1)^2/2) := by
           rw [setIntegral_const,hlen,one_smul]
         _ ≤ ∫ x in J, gaussianPDFReal 0 1 x := by
           apply setIntegral_mono_on (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
             (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc
           intro x hx
           obtain ⟨hx₁,hx₂⟩ := hx
           simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
           apply mul_le_mul_of_nonneg_left _ K_pos.le
           apply Real.exp_le_exp.mpr
           nlinarith [mul_nonneg (show 0 ≤ a+1+x by linarith) (show 0 ≤ a+1-x by linarith)]
         _ = ν.real J := mass.symm
         _ ≤ Phi (-a) := measureReal_mono (show J ⊆ Iic (-a) from fun _ h => h.2)
  · have B := measure_le_le_exp_mul_mgf (X:=id) (μ:=ν) (-a) (neg_nonpos.mpr ha) int
    rw [mg,←Real.exp_add] at B
    convert B using 1
    congr 1
    ring

/-- Logarithmic Gaussian tail limit for the paper's actual CDF. -/
theorem log_tail : Tendsto (fun a : ℝ => -Real.log (Phi (-a)) / a^2) atTop (𝓝 (1/2)) := by
  let c := 1/2 - Real.log K
  have b (a : ℝ) (ha : 0 < a) :
      1/2 ≤ -Real.log (Phi (-a))/a^2 ∧
      -Real.log (Phi (-a))/a^2 ≤ 1/2 + a⁻¹ + c*(a⁻¹)^2 := by
    obtain ⟨L,U⟩ := bounds a ha.le
    have hp := mul_pos K_pos (Real.exp_pos (-(a+1)^2/2))
    have ll := Real.log_le_log hp L
    have uu := Real.log_le_log (hp.trans_le L) U
    rw [Real.log_mul K_pos.ne' (Real.exp_pos _).ne',Real.log_exp] at ll
    rw [Real.log_exp] at uu
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
      linarith
    · have ub : -Real.log (Phi (-a)) ≤ (a+1)^2/2 - Real.log K := by linarith
      apply (div_le_div_of_nonneg_right ub (sq_nonneg _)).trans_eq
      dsimp [c]; field_simp; ring
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have ht : Tendsto (fun a : ℝ => 1/2+a⁻¹+c*(a⁻¹)^2) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)/2)).add hi).add
      ((tendsto_const_nhds (x := c)).mul (hi.pow 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_gt_atTop (0:ℝ)).mono (fun a h => (b a h).1))
    ((eventually_gt_atTop (0:ℝ)).mono (fun a h => (b a h).2))

/-- Divergent effective signal gives the exponent one eighth. -/
theorem risk_exponent {α : Type*} {l : Filter α} {D : α → ℝ} {N : α → ℕ}
    (h : Tendsto (fun i => Real.sqrt (N i) * D i) l atTop) :
    Tendsto (fun i => -Real.log (Phi (-(Real.sqrt (N i) * D i / 2))) /
      ((N i : ℝ) * D i ^ 2)) l (𝓝 (1/8)) := by
  let u i := Real.sqrt (N i) * D i / 2
  have ht : Tendsto u l atTop := h.atTop_div_const (by norm_num : 0 < (2:ℝ))
  have e (i) : -Real.log (Phi (-u i))/((N i : ℝ) * D i ^ 2) =
      (-Real.log (Phi (-u i))/ (u i)^2)/4 := by
    rw [div_div]
    congr 1
    dsimp [u]; rw [div_pow, mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  change Tendsto (fun i => -Real.log (Phi (-u i)) / ((N i:ℝ)*D i^2)) l _
  simp_rw [e]
  convert (log_tail.comp ht).div_const 4 using 1; norm_num

end GaussianTail
