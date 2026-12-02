import TwoReadings
import Mathlib.Topology.Algebra.Order.Field
open MeasureTheory Set Filter Topology
namespace OddResponse
noncomputable section

/-- All probability laws on the closed physical interval with the stated query mass. -/
def Fits (μ : Measure ℝ) (h : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, |t|≤1) ∧ (1/2 : ℝ) ≤ μ.real {h}

def risk (p : ℕ) (μ : Measure ℝ) : ℝ :=
  (∫ t, t^p ∂μ)^2 + (∫ t, (t^p)^2 ∂μ)^2

def risks (p : ℕ) (h : ℝ) : Set ℝ := {r | ∃ μ : Measure ℝ, Fits μ h ∧ r=risk p μ}

/-- The atom forces a supporting half-space in the two raw power moments. -/
theorem support_halfspace {μ : Measure ℝ} {h : ℝ} (hf : Fits μ h) (p : ℕ) :
    (h^p)^2 ≤ (∫ t, (t^p)^2 ∂μ) + 2*h^p*(∫ t, t^p ∂μ) := by
  obtain ⟨hprob,hs,ha⟩ := hf
  letI := hprob
  have hi : ∀ d : ℕ, Integrable (fun t : ℝ => t^d) μ := by
    intro d
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow d).aestronglyMeasurable
    filter_upwards [hs] with t ht
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_one₀ (abs_nonneg t) ht
  have hj : Integrable (fun t : ℝ => (t^p)^2) μ := by simpa [pow_mul] using hi (p*2)
  have hlin := (hi p).const_mul (2*h^p)
  have hsum : Integrable (fun t : ℝ => (t^p)^2+2*h^p*t^p) μ := hj.add hlin
  have up := integral_mono
    ((integrable_const ((h^p+h^p)^2)).indicator (measurableSet_singleton h))
    ((hj.add hlin).add (integrable_const ((h^p)^2)))
    (fun t => by
      by_cases he : t=h
      · subst t; simp; ring_nf; rfl
      · simp [he,Set.indicator_of_not_mem]; nlinarith [sq_nonneg (t^p+h^p)])
  rw [integral_indicator_const _ (measurableSet_singleton h)] at up
  change μ.real {h} • (h^p+h^p)^2 ≤ ∫ t, ((t^p)^2+2*h^p*t^p)+(h^p)^2 ∂μ at up
  rw [integral_add hsum (integrable_const _),integral_add hj hlin,integral_const_mul,integral_const] at up
  simp only [smul_eq_mul,measureReal_univ_eq_one,one_mul] at up
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (h^p+h^p))]

theorem finite_lower {μ : Measure ℝ} {h : ℝ} (hf : Fits μ h) (p : ℕ) :
    (h^p)^4 / (1+4*(h^p)^2) ≤ risk p μ := by
  let u := (∫ t, t^p ∂μ)
  let v := (∫ t, (t^p)^2 ∂μ)
  have hs : (h^p)^2 ≤ v+2*h^p*u := support_halfspace hf p
  have hs2 := pow_le_pow_left₀ (sq_nonneg _) hs 2
  change _ ≤ u^2+v^2
  apply (div_le_iff₀ (show 0<1+4*(h^p)^2 by positivity)).2
  nlinarith only [hs2,sq_nonneg (u-2*h^p*v)]

/-- Physical matching upper construction at the two rates ±h. -/
theorem witness {p : ℕ} (hp : Odd p) {h : ℝ} (hh : |h|≤1) (hn : h≠0) :
    (h^p)^4 ∈ risks p h := by
  let μ := TwoReadings.pairLaw (1/2) h (-h)
  have hf : Fits μ h := by
    refine ⟨TwoReadings.pairProbability _ _ _ (by norm_num) (by norm_num),?_,?_⟩
    · filter_upwards [TwoReadings.pairSupport (1/2) h (-h)] with x hx
      rcases hx with rfl|rfl
      · exact hh
      · simpa using hh
    · rw [show μ=TwoReadings.pairLaw (1/2) h (-h) by rfl,TwoReadings.pairAnchor _ _ _ (by norm_num) (by intro he; apply hn; linarith)]
  refine ⟨μ,hf,?_⟩
  simp only [risk,μ,TwoReadings.pairIntegral _ _ _ _ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1),hp.neg_pow]
  ring

theorem bracket {p : ℕ} (hp : Odd p) {h : ℝ} (hh : |h|≤1) (hn : h≠0) :
    (h^p)^4/(1+4*(h^p)^2) ≤ sInf (risks p h) ∧ sInf (risks p h) ≤ (h^p)^4 := by
  have lo : ∀ z∈risks p h, (h^p)^4/(1+4*(h^p)^2) ≤ z := by
    rintro z ⟨μ,hf,rfl⟩; exact finite_lower hf _
  have hu := witness hp hh hn
  exact ⟨le_csInf ⟨_,hu⟩ lo,csInf_le ⟨_,lo⟩ hu⟩

/-- For odd p the sharp squared statistical distance has physical displacement
exponent 4p. This theorem ranges over all admissible probability measures. -/
theorem collision {p : ℕ} (hp : Odd p) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ n, h n≠0) :
    Tendsto (fun n => sInf (risks p (h n))/(h n)^(4*p)) atTop (𝓝 1) := by
  have hp0 : p≠0 := by intro he; subst p; simp at hp
  have hz : Tendsto (fun n => (h n)^p) atTop (𝓝 0) := by simpa [hp0] using hh.pow p
  have den : Tendsto (fun n => 1+4*((h n)^p)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(4:ℝ))).mul (hz.pow 2))
  have low : Tendsto (fun n => 1/(1+4*((h n)^p)^2)) atTop (𝓝 1) := by
    simpa only [div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div den (by norm_num)
  have eventual : ∀ᶠ n in atTop, |h n|≤1 := by
    filter_upwards [hh.eventually_const_lt (show (-1:ℝ)<0 by norm_num),hh.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n l r
    exact abs_le.mpr ⟨l.le,r.le⟩
  have hfour : ∀ n, 0<((h n)^p)^4 := by
    intro n
    have hh2 := sq_pos_of_ne_zero (pow_ne_zero p (hn n))
    nlinarith only [sq_pos_of_pos hh2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (tendsto_const_nhds (x:=(1:ℝ)))
  · filter_upwards [eventual] with n he
    have b := (bracket hp he (hn n)).1
    rw [Nat.mul_comm 4 p,pow_mul]
    have pos := hfour n
    apply (le_div_iff₀ pos).2
    simpa [div_eq_mul_inv,mul_comm] using b
  · filter_upwards [eventual] with n he
    have b := (bracket hp he (hn n)).2
    rw [Nat.mul_comm 4 p,pow_mul]
    exact (div_le_one (hfour n)).2 b

end
end OddResponse