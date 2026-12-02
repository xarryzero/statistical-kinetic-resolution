import SharpLimit
import RateCoordinates

namespace SharpTwo
open Filter Set MeasureTheory Topology RateCoordinates
noncomputable section

/-- Raw Gaussian quadratic risk over all probabilities on nonnegative finite
rates with an atom of at least a at q. The null is a single rate k. -/
def kineticRisks (A B C t k q a : ℝ) : Set ℝ :=
  {d | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ r ∂μ, 0 ≤ r) ∧
     a ≤ μ.real {q} ∧ d = energy A B C
       ((∫ r, Real.exp (-t*r) ∂μ)-encode t k)
       ((∫ r, Real.exp (-(2*t)*r) ∂μ)-(encode t k)^2)}

theorem moment_pair {t : ℝ} (ht : 0<t) (μ : Measure ℝ) :
    ((∫ y,y ∂μ.map (encode t)) = ∫ r,Real.exp (-t*r) ∂μ) ∧
    ((∫ y,y^2 ∂μ.map (encode t)) = ∫ r,Real.exp (-(2*t)*r) ∂μ) :=
  ⟨by simpa using consecutiveMoment ht μ 1,by simpa using consecutiveMoment ht μ 2⟩

theorem kinetic_risks_eq {A B C k q t a : ℝ} (ht : 0<t) :
    kineticRisks A B C t k q a =
    risks A B C (encode t k) (encode t q-encode t k) a := by
  ext v
  constructor
  · rintro ⟨μ,hp,hs,hh,he⟩
    letI := hp
    have hp' : IsProbabilityMeasure (μ.map (encode t)) := isProbabilityMeasure_map
      (measurableEncode t).aemeasurable
    have hs' : ∀ᵐ y ∂μ.map (encode t), y ∈ Ioc (0:ℝ) 1 := by
      apply (ae_map_iff (measurableEncode t).aemeasurable measurableSet_Ioc).2
      filter_upwards [hs] with y h
      exact imagePhysical ht h
    refine ⟨μ.map (encode t),⟨hp',hs',?_⟩,?_⟩
    · simpa [add_sub_cancel,atomMass ht] using (show a ≤ (μ.map (encode t)).real {encode t q} by
        rwa [atomMass ht])
    · rw [(moment_pair ht μ).1,(moment_pair ht μ).2]; exact he
  · rintro ⟨ν,⟨hp,hs,hh⟩,he⟩
    letI := hp
    let μ := ν.map (decode t)
    have hp' : IsProbabilityMeasure μ := isProbabilityMeasure_map (measurableDecode t).aemeasurable
    have hs' : ∀ᵐ k ∂μ, 0≤k := by
      apply (ae_map_iff (measurableDecode t).aemeasurable measurableSet_Ici).2
      filter_upwards [hs] with y hy
      exact inversePhysical ht hy
    have hinv : μ.map (encode t) = ν := by
      dsimp [μ]
      rw [Measure.map_map (measurableEncode t) (measurableDecode t)]
      calc
        _ = ν.map id := by
          apply Measure.map_congr
          filter_upwards [hs] with y hy
          exact encodeDecode ht hy.1
        _ = _ := Measure.map_id
    have heq : encode t k + (encode t q-encode t k) = encode t q := by ring
    refine ⟨μ,hp',hs',?_,?_⟩
    · rw [← atomMass ht μ q,hinv,←heq]; exact hh
    · rw [←(moment_pair ht μ).1,←(moment_pair ht μ).2,hinv]; exact he

theorem kinetic_collision {A B C t k a : ℝ} (ht : 0<t) (hk : 0<k)
    (hA : 0<A) (hD : 0<det A B C) (ha : 0≤a) (ha' : a<1)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 k)) (hne : ∀ n, q n ≠ k) :
    Tendsto (fun n => sInf (kineticRisks A B C t k (q n) a)/(encode t (q n)-encode t k)^4)
      atTop (𝓝 ((odds a)^2/var A B C (2*encode t k))) := by
  have hx : encode t k ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hk))⟩
  have he : Tendsto (fun n => encode t (q n)) atTop (𝓝 (encode t k)) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds (x:=t)).mul hq).neg)
  have hh : Tendsto (fun n => encode t (q n)-encode t k) atTop (𝓝 0) := by
    simpa using he.sub (tendsto_const_nhds (x:=encode t k))
  have hn : ∀ n, encode t (q n)-encode t k ≠ 0 := fun n h => hne n
    ((show Function.LeftInverse (decode t) (encode t) from decodeEncode ht).injective (sub_eq_zero.mp h))
  simpa only [kinetic_risks_eq ht] using two_channel_collision hA hD hx ha ha' hh hn
end
end SharpTwo
#print axioms SharpTwo.kinetic_risks_eq
#print axioms SharpTwo.kinetic_collision

