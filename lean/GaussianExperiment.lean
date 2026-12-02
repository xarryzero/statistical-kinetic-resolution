import GaussianDecision
import Mathlib.MeasureTheory.Integral.Prod
import SeparationGeometry

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
namespace GaussianExperiment
open GaussianDecision

variable {Y : Type*} [MeasurableSpace Y]

structure Test (Y : Type*) [MeasurableSpace Y] where
  p : ℝ × Y → ℝ
  measurable : Measurable p
  bound : ∀ x, p x ∈ Icc 0 1

theorem bounded_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2))

def marginal (t : Test Y) (ν : Measure Y) [IsProbabilityMeasure ν] : Rule where
  p x := ∫ y, t.p (x,y) ∂ν
  measurable := t.measurable.stronglyMeasurable.integral_prod_right'.measurable
  bound x := by
    constructor
    · exact integral_nonneg (fun y => (t.bound (x,y)).1)
    · calc
        _ ≤ ∫ _ : Y, (1:ℝ) ∂ν := integral_mono
          (bounded_int ν (t.measurable.comp measurable_prodMk_left) (fun y => t.bound (x,y)))
          (integrable_const _) (fun y => (t.bound (x,y)).2)
        _ = 1 := by simp

def detector : Test Y where
  p x := mid.p x.1
  measurable := mid.measurable.comp measurable_fst
  bound x := mid.bound x.1

def experiment (u : ℝ) (ν : Measure Y) := (gaussianReal u 1).prod ν

theorem detection (u : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (t : Test Y) :
    ∫ x, t.p x ∂experiment u ν = reject u (marginal t ν) := by
  rw [reject_law,experiment,integral_prod _ (bounded_int _ t.measurable t.bound)]
  rfl

theorem missed (u : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (t : Test Y) :
    ∫ x, (1-t.p x) ∂experiment u ν = accept u (marginal t ν) := by
  rw [accept_law,experiment,integral_prod _ (bounded_int _ (measurable_const.sub t.measurable)
    (fun x => ⟨sub_nonneg.mpr (t.bound x).2,by linarith [(t.bound x).1]⟩))]
  apply integral_congr_ae
  filter_upwards with x
  have hi : Integrable (fun y => t.p (x,y)) ν := bounded_int ν
    (t.measurable.comp measurable_prodMk_left) (fun y => t.bound (x,y))
  rw [integral_sub (integrable_const (1:ℝ)) hi]
  simp [marginal]

theorem marginal_detector (ν : Measure Y) [IsProbabilityMeasure ν] :
    marginal (detector : Test Y) ν = mid := by
  have ext {s t : Rule} (h : s.p = t.p) : s=t := by cases s; cases t; congr
  apply ext
  funext x
  simp [marginal,detector]

/-- In coordinates along the separating normal, the nuisance may have any law.
The null and a closest alternative agree on that nuisance; all alternatives have
a standard Gaussian location channel on the indicated side. Tests observe BOTH coordinates. -/
theorem minimax {J : Type*} (j₀ : J) (u : J → ℝ) (ν : J → Measure Y)
    [∀ j, IsProbabilityMeasure (ν j)] {a : ℝ} (ha : 0 ≤ a) (touch : u j₀ = a)
    (side : ∀ j, a ≤ u j) :
    let cost := fun (t : Test Y) =>
      sSup (insert (∫ x, t.p x ∂experiment (-a) (ν j₀))
        (Set.range (fun j => ∫ x, (1-t.p x) ∂experiment (u j) (ν j))))
    IsLeast (Set.range cost) (Phi (-a)) := by
  dsimp only
  simp_rw [detection,missed]
  have bounded (t : Test Y) : BddAbove (insert (reject (-a) (marginal t (ν j₀)))
      (Set.range fun j => accept (u j) (marginal t (ν j)))) := by
    apply BddAbove.insert
    exact ⟨1,fun _ ⟨j,e⟩ => e ▸ (acceptance_bounds _ _).2⟩
  have eq0 : reject (-a) mid = Phi (-a) := (midpoint_equal a).trans (midpoint_accept a)
  constructor
  · refine ⟨detector,?_⟩
    simp_rw [marginal_detector,midpoint_accept,eq0]
    apply le_antisymm
    · apply csSup_le ⟨_,Set.mem_insert _ _⟩
      rintro _ (h|⟨j,rfl⟩)
      · exact h.le
      · exact phi_mono (neg_le_neg (side j))
    · apply le_csSup _ (Set.mem_insert _ _)
      simpa only [marginal_detector,midpoint_accept,eq0] using bounded detector
  · rintro _ ⟨t,rfl⟩
    rw [← eq0]
    apply (two_point a ha (marginal t (ν j₀))).trans
    apply max_le (le_csSup (bounded t) (Set.mem_insert _ _))
    apply le_csSup (bounded t) (Set.mem_insert_of_mem _ ?_)
    exact ⟨j₀,by simp only [touch]⟩

end GaussianExperiment
