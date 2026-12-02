import StieltjesTimeCompact
import Mathlib.MeasureTheory.Measure.Restrict
open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace StieltjesAddedPoint

abbrev Axis:=ℝ⊕Unit
def atInf : Axis := Sum.inr ()
def incl : ℝ→Axis := Sum.inl
def finite (μ : Measure Axis) := Measure.comap incl μ
def tail (μ : Measure Axis) := μ.real {atInf}

theorem emb : MeasurableEmbedding incl :=
  ⟨Sum.inl_injective,measurable_inl,fun _ hs=>hs.inl_image⟩

theorem complement : (Set.range incl)ᶜ=({atInf}:Set Axis) := by
  ext x
  cases x with
  | inl x => simp [incl,atInf]
  | inr x => cases x; simp [incl,atInf]

theorem fin_apply (μ : Measure Axis) (s : Set ℝ) (hs : MeasurableSet s) : finite μ s=μ (incl '' s) :=
  Measure.comap_apply incl emb.injective emb.measurableSet_image' μ hs

theorem fin_univ (μ : Measure Axis) : finite μ univ=μ (Set.range incl) := by
  rw [fin_apply _ _ MeasurableSet.univ,image_univ]

instance finite_measure (μ : Measure Axis) [IsFiniteMeasure μ] : IsFiniteMeasure (finite μ) :=
  ⟨(fin_univ μ).trans_lt (measure_lt_top ..)⟩

theorem total (μ : Measure Axis) [IsProbabilityMeasure μ] : (finite μ).real univ+tail μ=1 := by
  have eqn:=measure_add_measure_compl (μ:=μ) emb.measurableSet_range
  rw [complement,measure_univ] at eqn
  rw [tail,measureReal_def,fin_univ,measureReal_def,←ENNReal.toReal_add (measure_ne_top μ (Set.range incl)) (measure_ne_top μ {atInf}),eqn,ENNReal.toReal_one]

theorem at_point (μ : Measure Axis) (z : ℝ) : (finite μ).real {z}=μ.real {incl z} := by
  rw [measureReal_def,fin_apply _ _ (measurableSet_singleton _),image_singleton,measureReal_def]

/-- Every compactified experiment extends the raw response to value zero
at infinity, and its integral is exactly the reading of the finite part. -/
theorem expectation (μ : Measure Axis) (f : ℝ→ℝ) :
    (∫s,Sum.elim f (fun _ : Unit=>0) s ∂μ)=∫x,f x ∂finite μ := by
  let F:=Sum.elim f (fun _ : Unit=>0)
  have rep : (Set.range incl).indicator F=F := by
    funext s
    cases s with
    | inl s => exact indicator_of_mem (show Sum.inl s∈Set.range incl from ⟨s,rfl⟩) F
    | inr s => simp [F,Set.indicator,incl]
  have ri:=integral_indicator (μ:=μ) (f:=F) emb.measurableSet_range
  rw [rep,←emb.map_comap μ] at ri
  rw [ri]
  exact emb.integral_map F

theorem physical_support (μ : Measure Axis) (sup : ∀ᵐ s ∂μ, Sum.elim (fun x : ℝ=>0≤x) (fun _ : Unit=>True) s) :
    ∀ᵐ x ∂finite μ,0≤x := by
  rw [ae_iff] at sup ⊢
  rw [fin_apply _ _ (by simpa using (measurableSet_lt measurable_id measurable_const : MeasurableSet {x : ℝ | x<0}))]
  apply le_antisymm _ (zero_le _)
  rw [←sup]
  apply measure_mono
  rintro s ⟨x,hx,rfl⟩
  exact hx

/-- Two probabilities with the same finite restriction and zero endpoint mass
are equal on every measurable set, including the added point. -/
theorem no_infinity (μ : Measure Axis) [IsProbabilityMeasure μ] (ht : tail μ=0) :
    μ=(finite μ).map incl := by
  have ep : μ {atInf}=0 := ((ENNReal.toReal_eq_zero_iff _).mp ht).resolve_right (measure_ne_top μ {atInf})
  have su : ∀ᵐ x ∂μ,x∈Set.range incl := by
    rw [ae_iff]; exact (show {a | a ∉ Set.range incl}=({atInf}:Set Axis) from complement) ▸ ep
  rw [show (finite μ).map incl=μ.restrict (Set.range incl) from emb.map_comap μ,Measure.restrict_eq_self_of_ae_mem su]
end StieltjesAddedPoint