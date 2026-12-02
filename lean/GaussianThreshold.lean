import GaussianDecision

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace GaussianThreshold
open GaussianDecision

def shifted (t : ℝ) : Rule where
  p x := mid.p (x-t)
  measurable := mid.measurable.comp (measurable_id.sub_const t)
  bound x := mid.bound (x-t)

theorem accept_shift (m t : ℝ) : accept m (shifted t) = Phi (t-m) := by
  have e := gaussianReal_map_add_const (μ := m) (v := 1) (-t)
  have H := accept_law (m + -t) mid
  rw [← e,integral_map (φ := fun x : ℝ => x + -t) (f := fun x : ℝ => 1-mid.p x)
    (measurable_id.add_const _).aemeasurable (measurable_const.sub mid.measurable).aestronglyMeasurable] at H
  rw [accept_law,← show -(m + -t) = t-m by ring,← midpoint_accept,H]
  rfl

theorem reject_shift (m t : ℝ) : reject m (shifted t) = Phi (m-t) := by
  have H := reject_law (m + -t) mid
  rw [← gaussianReal_map_add_const (μ := m) (v := 1) (-t),
    integral_map (φ := fun x : ℝ => x + -t) (f := mid.p) (measurable_id.add_const _).aemeasurable
      mid.measurable.aestronglyMeasurable] at H
  have he : reject (m + -t) mid = Phi (m-t) := by
    simpa [sub_eq_add_neg] using (midpoint_equal (-(m + -t))).trans (midpoint_accept _)
  rw [← he,H,reject_law]; rfl

theorem tilt (a x : ℝ) :
    gaussianPDFReal a 1 x = Real.exp (2*a*x)*gaussianPDFReal (-a) 1 x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem weighted (a t : ℝ) (ha : 0 ≤ a) (s : Rule) :
    Real.exp (2*a*t)*reject (-a) (shifted t)+accept a (shifted t) ≤
      Real.exp (2*a*t)*reject (-a) s+accept a s := by
  let k := Real.exp (2*a*t)
  have pw (x : ℝ) : k*((shifted t).p x * gaussianPDFReal (-a) 1 x) +
      (1-(shifted t).p x)*gaussianPDFReal a 1 x ≤
      k*(s.p x*gaussianPDFReal (-a) 1 x)+(1-s.p x)*gaussianPDFReal a 1 x := by
    rw [tilt a x]
    dsimp [k]
    have ord (x y : ℝ) (h : x ≤ y) : Real.exp (2*a*x) ≤ Real.exp (2*a*y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))
    have nonneg := gaussianPDFReal_nonneg (-a) 1 x
    rcases lt_trichotomy x t with h|rfl|h
    · have A : (shifted t).p x=0 := by simp [shifted,mid,h]
      rw [A]
      nlinarith [mul_nonneg (mul_nonneg (s.bound x).1 nonneg) (sub_nonneg.mpr (ord x t h.le))]
    · ring_nf; rfl
    · have A : (shifted t).p x=1 := by simp [shifted,mid,h,not_lt.mpr h.le]
      rw [A]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (s.bound x).2) nonneg)
        (sub_nonneg.mpr (ord t x h.le))]
  have I (s : Rule) : Integrable (fun x => k*(s.p x*gaussianPDFReal (-a) 1 x)) :=
    (int_reject _ _).const_mul _
  have H := integral_mono ((I _).add (int_accept _ _)) ((I _).add (int_accept _ _)) pw
  simp only [Pi.add_apply,integral_add (I _) (int_accept _ _),integral_const_mul] at H
  exact H

theorem strict_cdf : StrictMono Phi := by
  intro a b h
  let μ := gaussianReal 0 1
  have G : μ (Ioc a b) ≠ 0 := by
    intro H
    have H' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal) ≠ 0) H
    simp [Real.volume_Ioc,ENNReal.ofReal_eq_zero,not_le.mpr (sub_pos.mpr h)] at H'
  have pos : 0 < μ.real (Ioc a b) := ENNReal.toReal_pos G (measure_ne_top _ _)
  have dis : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr (fun y hy hz => (not_lt.mpr hy) hz.1)
  have U : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic h.le
  change μ.real (Iic a) < μ.real (Iic b)
  rw [← U, measureReal_union dis measurableSet_Ioc]
  linarith

theorem targets {a z₁ z₂ : ℝ} (ha : 0 ≤ a) :
    (∃ s : Rule, reject (-a) s ≤ Phi (-z₁) ∧ accept a s ≤ Phi (-z₂)) ↔ z₁+z₂ ≤ 2*a := by
  let t := z₁-a
  have e : -a-t = -z₁ := by dsimp [t]; ring
  constructor
  · rintro ⟨s,hs,hs'⟩
    have H := weighted a t ha s
    rw [reject_shift,accept_shift,e] at H
    have q := mul_le_mul_of_nonneg_left hs (Real.exp_pos (2*a*t)).le
    have v := strict_cdf.le_iff_le.mp (show Phi (t-a) ≤ Phi (-z₂) by linarith)
    dsimp [t] at v; linarith
  · intro h
    exact ⟨shifted t,by rw [reject_shift,e],by
      rw [accept_shift]; exact phi_mono (by dsimp [t]; linarith)⟩

end GaussianThreshold
