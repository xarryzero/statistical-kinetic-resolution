import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace GaussianDecision

structure Rule where
  p : ℝ → ℝ
  measurable : Measurable p
  bound : ∀ x, p x ∈ Icc 0 1

def mid : Rule where
  p x := if x < 0 then 0 else if 0 < x then 1 else 1/2
  measurable := Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  bound x := by split_ifs <;> constructor <;> norm_num

def reject (μ : ℝ) (s : Rule) := ∫ x, s.p x * gaussianPDFReal μ 1 x
def accept (μ : ℝ) (s : Rule) := ∫ x, (1 - s.p x) * gaussianPDFReal μ 1 x

theorem reject_law (μ : ℝ) (s : Rule) :
    reject μ s = ∫ x, s.p x ∂gaussianReal μ 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp [reject, mul_comm, smul_eq_mul]

theorem int_reject (μ : ℝ) (s : Rule) :
    Integrable (fun x => s.p x * gaussianPDFReal μ 1 x) :=
  (integrable_gaussianPDFReal μ 1).bdd_mul' s.measurable.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (s.bound x).1] using (s.bound x).2))

theorem int_accept (μ : ℝ) (s : Rule) :
    Integrable (fun x => (1 - s.p x) * gaussianPDFReal μ 1 x) :=
  (integrable_gaussianPDFReal μ 1).bdd_mul' (measurable_const.sub s.measurable).aestronglyMeasurable
    (c := 1) (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (s.bound x).2)]
      linarith [(s.bound x).1]))

theorem midpoint_sym (x : ℝ) : mid.p (-x) = 1 - mid.p x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [mid,h,not_lt.mpr h.le]
  · norm_num [mid]
  · simp [mid,h,not_lt.mpr h.le]

theorem pdf_reflect (a x : ℝ) : gaussianPDFReal (-a) 1 (-x) = gaussianPDFReal a 1 x := by
  unfold gaussianPDFReal
  congr 2
  ring

theorem midpoint_equal (a : ℝ) : reject (-a) mid = accept a mid := by
  unfold reject accept
  rw [← integral_neg_eq_self (fun x => mid.p x * gaussianPDFReal (-a) 1 x)]
  simp_rw [midpoint_sym, pdf_reflect]

theorem two_point (a : ℝ) (ha : 0 ≤ a) (s : Rule) :
    reject (-a) mid ≤ max (reject (-a) s) (accept a s) := by
  have cmp (x : ℝ) : mid.p x * gaussianPDFReal (-a) 1 x + (1-mid.p x) * gaussianPDFReal a 1 x ≤
      s.p x * gaussianPDFReal (-a) 1 x + (1-s.p x) * gaussianPDFReal a 1 x := by
    have ord (u v : ℝ) (h : (x-u)^2 ≤ (x-v)^2) :
        gaussianPDFReal v 1 x ≤ gaussianPDFReal u 1 x := by
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by linarith)
    rcases lt_trichotomy x 0 with hx|hx|hx
    · have h := ord (-a) a (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hx.le ha])
      simp only [mid, if_pos hx]
      nlinarith [mul_nonneg (s.bound x).1 (sub_nonneg.mpr h)]
    · subst x
      have h : gaussianPDFReal (-a) 1 0 = gaussianPDFReal a 1 0 := by simpa using pdf_reflect a 0
      rw [h]; ring_nf; rfl
    · have h := ord a (-a) (by nlinarith [mul_nonneg hx.le ha])
      simp only [mid, if_neg (not_lt.mpr hx.le), if_pos hx]
      nlinarith [mul_nonneg (sub_nonneg.mpr (s.bound x).2) (sub_nonneg.mpr h)]
  have q := integral_mono ((int_reject (-a) mid).add (int_accept a mid))
            ((int_reject (-a) s).add (int_accept a s)) cmp
  simp only [Pi.add_apply,integral_add (int_reject _ _) (int_accept _ _)] at q
  change reject (-a) mid + accept a mid ≤ reject (-a) s + accept a s at q
  linarith [midpoint_equal a, le_max_left (reject (-a) s) (accept a s),
    le_max_right (reject (-a) s) (accept a s)]

theorem budget_iff (N : ℕ) {D z : ℝ} (hD : 0 < D) (hz : 0 < z) :
    z ≤ Real.sqrt N * D ↔ ⌈(z/D)^2⌉₊ ≤ N := by
  rw [Nat.ceil_le]
  have hn := Real.sq_sqrt (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have hs := Real.sqrt_nonneg (N:ℝ)
  rw [← div_le_iff₀ hD]
  constructor <;> intro h
  · nlinarith [sq_le_sq' (by linarith [div_pos hz hD] : -√(N:ℝ) ≤ z/D) h]
  · nlinarith [sq_nonneg (z/D-Real.sqrt N), div_pos hz hD]
theorem accept_law (μ : ℝ) (s : Rule) :
    accept μ s = ∫ x, (1-s.p x) ∂gaussianReal μ 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp [accept, mul_comm, smul_eq_mul]

def Phi (z : ℝ) := (gaussianReal 0 1).real (Iic z)

theorem midpoint_accept (a : ℝ) : accept a mid = Phi (-a) := by
  rw [accept_law, ← show gaussianReal (0+a) 1 = gaussianReal a 1 by simp,
    ← gaussianReal_map_add_const (μ := 0) (v := 1) a,
    integral_map (f := fun x : ℝ => 1-mid.p x) (φ := fun x : ℝ => x+a)
      (measurable_id.add_const a).aemeasurable (measurable_const.sub mid.measurable).aestronglyMeasurable]
  unfold Phi
  rw [← integral_indicator_one measurableSet_Iic]
  apply integral_congr_ae
  have h : ∀ᵐ (x : ℝ) ∂(gaussianReal 0 1), x ≠ -a := by
    rw [ae_iff]
    simpa using ((gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal) ≠ 0))
      (measure_singleton (-a) : volume {-a} = 0))
  filter_upwards [h] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · rw [Set.indicator_of_mem (show x ∈ Iic (-a) from hx.le)]
    simp [mid,show x+a<0 by linarith]
  · rw [Set.indicator_of_not_mem (show x ∉ Iic (-a) from not_le.mpr hx)]
    simp [mid,show ¬x+a<0 by linarith,show 0<x+a by linarith]

theorem phi_mono : Monotone Phi := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

def worst (A : Set ℝ) (a : ℝ) (s : Rule) :=
  sSup (insert (reject (-a) s) ((fun u => accept u s) '' A))

theorem acceptance_bounds (u : ℝ) (s : Rule) : accept u s ∈ Icc 0 1 := by
  rw [accept_law]
  constructor
  · exact integral_nonneg (fun x => sub_nonneg.mpr (s.bound x).2)
  · calc
      _ ≤ ∫ _ : ℝ, (1:ℝ) ∂gaussianReal u 1 :=
        integral_mono_of_nonneg (ae_of_all _ (fun x => sub_nonneg.mpr (s.bound x).2))
          (integrable_const _) (ae_of_all _ (fun x => by change 1-s.p x ≤ 1; linarith [(s.bound x).1]))
      _ = 1 := by simp

theorem projected_minimax {a : ℝ} (ha : 0 ≤ a) {A : Set ℝ} (hit : a ∈ A)
    (side : ∀ u ∈ A, a ≤ u) : IsLeast (Set.range (worst A a)) (Phi (-a)) := by
  have h1 : reject (-a) mid = Phi (-a) := (midpoint_equal a).trans (midpoint_accept a)
  have hb (s : Rule) : BddAbove (insert (reject (-a) s) ((fun u => accept u s) '' A)) := by
    apply BddAbove.insert
    exact ⟨1, fun _ ⟨u,_,e⟩ => e ▸ (acceptance_bounds u s).2⟩
  constructor
  · refine ⟨mid,le_antisymm (csSup_le ⟨_,Set.mem_insert _ _⟩ ?_) ?_⟩
    · rintro v (hx|⟨u,hu,rfl⟩)
      · exact hx ▸ h1.le
      · change accept u mid ≤ Phi (-a)
        rw [midpoint_accept]
        exact phi_mono (neg_le_neg (side u hu))
    · rw [← h1]
      exact le_csSup (hb _) (Set.mem_insert _ _)
  · rintro _ ⟨s,rfl⟩
    rw [← h1]
    exact (two_point a ha s).trans (max_le (le_csSup (hb _) (Set.mem_insert _ _))
      (le_csSup (hb _) (Set.mem_insert_of_mem _ ⟨a,hit,rfl⟩)))

end GaussianDecision
