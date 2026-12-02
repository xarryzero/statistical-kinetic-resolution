import RateCoordinates
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Set MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace PhysicalMomentModel

/-- Survival coordinate zero denotes infinite rate. Finite nonnegative rates have 0 < y ≤ 1. -/
def means {n : ℕ} (t : Fin n → ℝ) (S : Set ℝ) (z a : ℝ) : Set (Fin n → ℝ) :=
  {m | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ S) ∧
    a ≤ μ.real {z} ∧ m = fun i => ∫ y, y ^ t i ∂μ}

def shift (j : ℕ) (y : ℝ) : ℝ := if y = 0 then 1 / ((j : ℝ) + 1) else y

theorem shift_measurable (j : ℕ) : Measurable (shift j) :=
  Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_id

theorem shift_finite (j : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    shift j y ∈ Ioc (0:ℝ) 1 := by
  by_cases h : y = 0
  · simp only [shift, h, if_pos]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  · simpa [shift,h] using And.intro (lt_of_le_of_ne hy.1 (Ne.symm h)) hy.2

theorem shift_preserves_query (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ)
    {z : ℝ} (hz : z ≠ 0) : μ.real {z} ≤ (μ.map (shift j)).real {z} := by
  rw [measureReal_def, measureReal_def, Measure.map_apply (shift_measurable _) (measurableSet_singleton _)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  have hx' : x = z := hx
  simp [hx',shift,hz]

theorem shift_mean_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => ∫ y : ℝ, y ^ t ∂(μ.map (shift j))) atTop (𝓝 (∫ y : ℝ, y ^ t ∂μ)) := by
  have hf := Real.continuous_rpow_const ht.le
  simp only [integral_map (shift_measurable _).aemeasurable hf.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro j
    exact (hf.measurable.comp (shift_measurable j)).aestronglyMeasurable
  · exact integrable_const 1
  · intro j
    filter_upwards [hμ] with y hy
    have hs := shift_finite j hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact Real.rpow_le_one hs.1.le hs.2 ht.le
  · apply Filter.Eventually.of_forall
    intro y
    apply hf.continuousAt.tendsto.comp
    by_cases h : y = 0
    · simpa [h,shift] using tendsto_one_div_add_atTop_nhds_zero_nat
    · simp [shift,h]

theorem compact_in_closure {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    {z a : ℝ} (hz : z ≠ 0) :
    means t (Icc 0 1) z a ⊆ closure (means t (Ioc 0 1) z a) := by
  rintro m ⟨μ,hp,hs,ha,rfl⟩
  letI := hp
  apply mem_closure_of_tendsto (tendsto_pi_nhds.mpr (fun i => shift_mean_limit μ hs (ht i)))
  apply Filter.Eventually.of_forall
  intro j
  refine ⟨μ.map (shift j),isProbabilityMeasure_map (shift_measurable j).aemeasurable,?_,
    ha.trans (shift_preserves_query μ j hz),rfl⟩
  exact (ae_map_iff (shift_measurable j).aemeasurable measurableSet_Ioc).2 (hs.mono fun y hy => shift_finite j hy)

theorem means_closure_eq {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    {z a : ℝ} (hz : z ≠ 0) :
    closure (means t (Ioc 0 1) z a) = closure (means t (Icc 0 1) z a) := by
  apply le_antisymm
  · apply closure_mono
    rintro m ⟨μ,hp,hs,ha,hm⟩
    exact ⟨μ,hp,hs.mono (fun _ hy => Ioc_subset_Icc_self hy),ha,hm⟩
  · exact closure_minimal (compact_in_closure t ht hz) isClosed_closure

/-- Arbitrary continuous whitening into a metric measurement space, including
non-Euclidean measurement norms. Both sides are infimal observable distances. -/
theorem finite_compact_distance {n : ℕ} {E : Type*} [PseudoMetricSpace E]
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) {z a : ℝ} (hz : z ≠ 0)
    (W : (Fin n → ℝ) → E) (hw : Continuous W) (reference : E) :
    Metric.infDist reference (W '' means t (Ioc 0 1) z a) =
    Metric.infDist reference (W '' means t (Icc 0 1) z a) := by
  rw [← Metric.infDist_closure, ← Metric.infDist_closure (x := reference) (s := W '' means t (Icc 0 1) z a)]
  congr 1
  rw [← closure_image_closure (s := means t (Ioc 0 1) z a) hw, means_closure_eq t ht hz, closure_image_closure hw]

def rateMeans {n : ℕ} (t : Fin n → ℝ) (q a : ℝ) : Set (Fin n → ℝ) :=
  {m | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ, 0 ≤ k) ∧
    a ≤ μ.real {q} ∧ m = fun i => ∫ k, Real.exp (-t i * k) ∂μ}

theorem raw_eq_survival {n : ℕ} (t : Fin n → ℝ) (q a : ℝ) :
    rateMeans t q a = means t (Ioc 0 1) (RateCoordinates.encode 1 q) a := by
  have h1 : (0:ℝ)<1 := zero_lt_one
  ext m
  constructor
  · rintro ⟨μ,hp,hs,ha,hm⟩
    letI := hp
    refine ⟨μ.map (RateCoordinates.encode 1), isProbabilityMeasure_map
      (RateCoordinates.measurableEncode 1).aemeasurable, ?_, ?_, ?_⟩
    · exact (ae_map_iff (RateCoordinates.measurableEncode 1).aemeasurable measurableSet_Ioc).2
        (hs.mono fun _ hk => RateCoordinates.imagePhysical h1 hk)
    · rwa [RateCoordinates.atomMass h1]
    · rw [hm]; funext i
      simpa using (RateCoordinates.observedIntegral h1 μ (t i)).symm
  · rintro ⟨ν,hp,hs,ha,hm⟩
    letI := hp
    let μ := ν.map (RateCoordinates.decode 1)
    have inv : μ.map (RateCoordinates.encode 1) = ν := by
      dsimp [μ]
      rw [Measure.map_map (RateCoordinates.measurableEncode _) (RateCoordinates.measurableDecode _)]
      calc
        _ = ν.map id := Measure.map_congr (hs.mono fun _ hy => RateCoordinates.encodeDecode h1 hy.1)
        _ = ν := Measure.map_id
    refine ⟨μ, isProbabilityMeasure_map (RateCoordinates.measurableDecode 1).aemeasurable, ?_, ?_, ?_⟩
    · exact (ae_map_iff (RateCoordinates.measurableDecode 1).aemeasurable measurableSet_Ici).2
        (hs.mono fun _ hy => RateCoordinates.inversePhysical h1 hy)
    · rwa [← RateCoordinates.atomMass h1 μ q, inv]
    · rw [hm]; funext i
      simpa [inv] using RateCoordinates.observedIntegral h1 μ (t i)

theorem raw_compact_distance {n : ℕ} {E : Type*} [PseudoMetricSpace E]
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (q a : ℝ)
    (W : (Fin n → ℝ) → E) (hw : Continuous W) (reference : E) :
    Metric.infDist reference (W '' rateMeans t q a) = Metric.infDist reference
      (W '' means t (Icc 0 1) (RateCoordinates.encode 1 q) a) := by
  rw [raw_eq_survival]
  exact finite_compact_distance t ht (Real.exp_ne_zero _) W hw reference

end PhysicalMomentModel