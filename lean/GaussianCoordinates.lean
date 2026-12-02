import GaussianContinuity
import GaussianExperiment
import GaussianThreshold
import PhysicalDecision
open Set Filter Topology MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
namespace GaussianCoordinates
open GaussianDecision GaussianExperiment
abbrev V (n : ℕ) := Fin n → ℝ

def joint {n : ℕ} (m z : ℝ × V n) := gaussianPDFReal m.1 1 z.1 * GaussianContinuity.pdf m.2 z.2
def prob {n : ℕ} (f : ℝ × V n → ℝ) (m : ℝ × V n) := ∫ z, f z * joint m z

theorem ji {n : ℕ} (m : ℝ × V n) : Integrable (joint m) :=
  (integrable_gaussianPDFReal _ _).mul_prod (GaussianContinuity.pdf_int m.2)

theorem jone {n : ℕ} (m : ℝ × V n) : ∫ z, joint m z = 1 := by
  unfold joint
  rw [volume_eq_prod,integral_prod_mul,GaussianContinuity.pdf_mass,
    integral_gaussianPDFReal_eq_one _ (one_ne_zero : (1:NNReal) ≠ 0),mul_one]

theorem jp {n : ℕ} (m z : ℝ × V n) : 0 ≤ joint m z := mul_nonneg
  (gaussianPDFReal_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)

def nuisance {n : ℕ} (t : Test (V n)) (s : V n) : Rule where
  p x := ∫ y, t.p (x,y) * GaussianContinuity.pdf s y
  measurable := by
    have hf : Measurable (fun z : ℝ × V n => t.p z * GaussianContinuity.pdf s z.2) := by
      apply t.measurable.mul
      unfold GaussianContinuity.pdf
      exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDFReal _ _).comp
        ((measurable_pi_apply i).comp measurable_snd))
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  bound x := by
    have hqp (y) : 0 ≤ GaussianContinuity.pdf s y := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
    constructor
    · exact integral_nonneg (fun y => mul_nonneg (t.bound _).1 (hqp y))
    · rw [← GaussianContinuity.pdf_mass s]
      exact integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (t.bound _).1 (hqp y))
        (GaussianContinuity.pdf_int _) (ae_of_all _ fun y => mul_le_of_le_one_left (hqp y) (t.bound _).2)

theorem prob_reduce {n : ℕ} (t : Test (V n)) (u : ℝ) (s : V n) :
    prob t.p (u,s) = reject u (nuisance t s) := by
  have hi := (ji (u,s)).bdd_mul' t.measurable.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (t.bound x).1] using (t.bound x).2)
  unfold prob
  rw [volume_eq_prod,integral_prod _ hi]
  unfold reject
  apply integral_congr_ae; filter_upwards with x
  change (∫ y, t.p (x,y)*(gaussianPDFReal u 1 x*GaussianContinuity.pdf s y)) =
    (∫ y, t.p (x,y)*GaussianContinuity.pdf s y)*gaussianPDFReal u 1 x
  rw [← integral_mul_const]; apply integral_congr_ae; filter_upwards with y; ring

theorem complement {n : ℕ} (t : Test (V n)) (m : ℝ × V n) :
    prob (fun x => 1-t.p x) m = 1 - prob t.p m := by
  have hi := (ji m).bdd_mul' t.measurable.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (t.bound x).1] using (t.bound x).2)
  unfold prob; simp_rw [sub_mul,one_mul]; rw [integral_sub (ji _) hi,jone]

theorem missed_reduce {n : ℕ} (t : Test (V n)) (u : ℝ) (s : V n) :
    prob (fun x => 1-t.p x) (u,s) = accept u (nuisance t s) := by
  rw [complement,prob_reduce]
  unfold accept reject; simp_rw [sub_mul,one_mul]
  rw [integral_sub (integrable_gaussianPDFReal _ _) (int_reject _ _),
    integral_gaussianPDFReal_eq_one _ (one_ne_zero : (1:NNReal) ≠ 0)]

theorem continuous_prob {n : ℕ} (f : ℝ × V n → ℝ) (mf : Measurable f)
    (hf : ∀ x, f x ∈ Icc 0 1) : Continuous (prob f) := by
  rw [continuous_iff_continuousAt]; intro c
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro m hm
  have normlim : Tendsto (fun j => ∫ z, |joint (m j) z-joint c z|) atTop (𝓝 0) := by
    apply GaussianContinuity.l1 volume _ _ (fun _ => ji _) (ji _) (fun _ _ => jp _ _) (jp c)
      (fun _ => by simp [jone])
    apply ae_of_all; intro z
    apply ContinuousAt.tendsto _ |>.comp hm
    apply Continuous.continuousAt; unfold joint GaussianContinuity.pdf gaussianPDFReal; fun_prop
  have hi (b : ℝ × V n) := (ji b).bdd_mul' mf.aestronglyMeasurable (c:=1)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp normlim ε hε] with j hj
  rw [Real.dist_eq] at hj ⊢; simp only [Function.comp_apply,prob]; rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
  apply ((norm_integral_le_integral_norm _).trans ?_).trans_lt
    ((le_abs_self _).trans_lt (by simpa using hj))
  apply integral_mono ((hi _ |>.sub (hi _)).norm) (((ji _).sub (ji _)).abs)
  intro x; simp only [Pi.sub_apply,Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (hf x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf x).2

def along {n : ℕ} (r : Rule) : Test (V n) where
  p z := r.p z.1
  measurable := r.measurable.comp measurable_fst
  bound z := r.bound z.1

theorem along_nuisance {n : ℕ} (r : Rule) (s : V n) : nuisance (along r) s=r := by
  have ext {t u : Rule} (h : t.p=u.p) : t=u := by cases t; cases u; congr
  apply ext; funext x
  simp [nuisance,along,integral_const_mul,GaussianContinuity.pdf_mass]

def feasible {n : ℕ} {E : Type*} (C : Set E) (g : E → ℝ × V n) (m : E) (α β : ℝ) :=
  ∃ T : Test (V n), prob T.p (g m) ≤ α ∧ ∀ y ∈ C, prob (fun z => 1-T.p z) (g y) ≤ β

theorem boundary {n : ℕ} {E : Type*} [TopologicalSpace E]
    {C : Set E} {m z : E} {g : E → ℝ × V n} (cont : Continuous g) (near : z ∈ closure C)
    {a : ℝ} (ha : 0 ≤ a) (source : (g m).1= -a) (touch : (g z).1=a)
    (same : (g z).2=(g m).2) (side : ∀ y ∈ C, a ≤ (g y).1) (z₁ z₂ : ℝ) :
    feasible C g m (Phi (-z₁)) (Phi (-z₂)) ↔ z₁+z₂ ≤ 2*a := by
  constructor
  · rintro ⟨T,h0,hC⟩
    have cf := (continuous_prob (fun x => 1-T.p x) (measurable_const.sub T.measurable)
      (fun x => ⟨sub_nonneg.mpr (T.bound x).2,by change 1-T.p x ≤ 1; linarith [(T.bound x).1]⟩)).comp cont
    have hc : closure C ⊆ {y | prob (fun x => 1-T.p x) (g y) ≤ Phi (-z₂)} :=
      closure_minimal hC (isClosed_le cf continuous_const)
    have hm := hc near
    change prob (fun x => 1-T.p x) ((g z).1,(g z).2) ≤ _ at hm
    change prob T.p ((g m).1,(g m).2) ≤ _ at h0
    rw [missed_reduce,touch,same] at hm
    rw [prob_reduce,source] at h0
    exact (GaussianThreshold.targets ha).mp ⟨_,h0,hm⟩
  · intro h
    let T := along (n:=n) (GaussianThreshold.shifted (z₁-a))
    refine ⟨T,?_,?_⟩
    · change prob T.p ((g m).1,(g m).2) ≤ _
      rw [prob_reduce,along_nuisance,GaussianThreshold.reject_shift,source]
      apply phi_mono; linarith
    · intro y hy
      change prob (fun x => 1-T.p x) ((g y).1,(g y).2) ≤ _
      rw [missed_reduce,along_nuisance,GaussianThreshold.accept_shift]
      exact phi_mono (by linarith [side y hy])

theorem risk {n : ℕ} {E : Type*} [TopologicalSpace E] {C : Set E} {m z : E}
    {g : E → ℝ × V n} (cont : Continuous g) (near : z ∈ closure C)
    {a : ℝ} (ha : 0 ≤ a) (source : (g m).1= -a) (touch : (g z).1=a)
    (same : (g z).2=(g m).2) (side : ∀ y ∈ C, a ≤ (g y).1) :
    IsLeast {b : ℝ | feasible C g m b b} (Phi (-a)) := by
  constructor
  · exact (boundary cont near ha source touch same side a a).mpr (by ring_nf; rfl)
  · rintro b ⟨T,h0,hC⟩
    have cf := (continuous_prob (fun x => 1-T.p x) (measurable_const.sub T.measurable)
      (fun x => ⟨sub_nonneg.mpr (T.bound x).2,by change 1-T.p x ≤ 1; linarith [(T.bound x).1]⟩)).comp cont
    have hc : closure C ⊆ {y | prob (fun x => 1-T.p x) (g y) ≤ b} :=
      closure_minimal hC (isClosed_le cf continuous_const)
    have hm := hc near
    change prob (fun x => 1-T.p x) ((g z).1,(g z).2) ≤ _ at hm
    change prob T.p ((g m).1,(g m).2) ≤ _ at h0
    rw [missed_reduce,touch,same] at hm
    rw [prob_reduce,source] at h0
    rw [← midpoint_accept,←midpoint_equal]
    exact (two_point a ha _).trans (max_le h0 hm)

/-- A fixed known-covariance experiment expressed in whitened orthonormal coordinates.
L reads the remaining coordinates and may in particular be an orthonormal chart
of the normal's orthogonal complement. The longitudinal coordinate is constructed
from the closed convex alternative and the reference. -/
theorem physical_test {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (I : Set ℝ) (f : ℝ → E) (hm : Measurable f) {B : ℝ} (hb : ∀ x ∈ I, ‖f x‖ ≤ B)
    (q mass : ℝ) (m : E) (L : E →L[ℝ] V n) (N : ℕ) (hN : 0 < N)
    (ne : (PhysicalCollision.alternatives I f q mass).Nonempty)
    (pos : 0 < Metric.infDist m (PhysicalCollision.alternatives I f q mass)) :
    let C := PhysicalCollision.alternatives I f q mass
    let D := Metric.infDist m C
    ∃ axis : E, ‖axis‖=1 ∧
      let g := fun y : E => (Real.sqrt N*(⟪axis,y-m⟫_ℝ-D/2),
        Real.sqrt N • L (y-m-⟪axis,y-m⟫_ℝ • axis))
      IsLeast {b : ℝ | feasible C g m b b} (Phi (-(Real.sqrt N*D/2))) ∧
      ∀ z₁ z₂ : ℝ, 0 < z₁+z₂ →
        (feasible C g m (Phi (-z₁)) (Phi (-z₂)) ↔ ⌈((z₁+z₂)/D)^2⌉₊ ≤ N) := by
  let C := PhysicalCollision.alternatives I f q mass
  let D := Metric.infDist m C
  have hp : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  obtain ⟨z,hz,e,en,_,u0,uz,hs,uz'⟩ := PhysicalDecision.separating_coordinates C ne
    (PhysicalDecision.convex_alternatives I f hm hb q mass) m _ hp pos
  let g := fun y : E => (Real.sqrt N*(⟪e,y-m⟫_ℝ-D/2),Real.sqrt N • L (y-m-⟪e,y-m⟫_ℝ • e))
  have cont : Continuous g := by dsimp [g]; fun_prop
  have same : (g z).2=(g m).2 := by simp [g,uz']
  have ha : 0 ≤ Real.sqrt (N:ℝ)*D/2 := by dsimp [D,C]; positivity
  have half : Real.sqrt (N:ℝ)*D=2*(Real.sqrt N*D/2) := by ring
  have side (y) (hy : y∈C) := hs y (subset_closure hy)
  refine ⟨e,en,risk (g:=g) cont hz ha u0 uz same side,?_⟩
  intro z₁ z₂ hsum
  rw [boundary (g:=g) cont hz ha u0 uz same side,← half]
  exact budget_iff N pos hsum

theorem zero_separation {n : ℕ} {E : Type*} [TopologicalSpace E] {C : Set E} {m : E}
    (g : E → ℝ × V n) (hg : Continuous g) (hm : m ∈ closure C) :
    IsLeast {b : ℝ | feasible C g m b b} (1/2) ∧
      ∀ α β : ℝ, α+β<1 → ¬ feasible C g m α β := by
  have sum (α β : ℝ) (h : feasible C g m α β) : 1 ≤ α+β := by
    obtain ⟨T,h0,h1⟩ := h
    have cf := (continuous_prob (fun x => 1-T.p x) (measurable_const.sub T.measurable)
      (fun x => ⟨sub_nonneg.mpr (T.bound x).2,by change 1-T.p x ≤ 1; linarith [(T.bound x).1]⟩)).comp hg
    have hc : closure C ⊆ {y | prob (fun x => 1-T.p x) (g y) ≤ β} :=
      closure_minimal h1 (isClosed_le cf continuous_const)
    have H := hc hm
    change prob (fun x => 1-T.p x) (g m) ≤ β at H
    rw [complement] at H; linarith
  let fair : Test (V n) := ⟨fun _ => 1/2,measurable_const,fun _ => ⟨by norm_num,by norm_num⟩⟩
  have p (b) : prob fair.p b = 1/2 := by simp [fair,prob,integral_const_mul,jone]
  refine ⟨⟨⟨fair,(p _).le,fun y _ => ?_⟩,fun b hb => ?_⟩,fun α β h hz => (not_le.mpr h) (sum _ _ hz)⟩
  · rw [complement,p]; norm_num
  · linarith [sum b b hb]
end GaussianCoordinates
