import CubicPhysical
import RateCoordinates
import Mathlib.Data.Matrix.Notation
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace CubicRates
open CubicLaw CubicFinite

def encode (τ a k : ℝ) := RateCoordinates.encode τ k-a
def decode (τ a y : ℝ) := RateCoordinates.decode τ (y+a)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem coordinate (T : ℝ→E) (ct : Continuous T) {τ : ℝ} (tp : 0<τ) (a : ℝ) (q lam : ℝ) :
    means (T ∘ encode τ a) (Ici 0) q lam = means T (Ioc (-a) (1-a)) (encode τ a q) lam := by
  let f := encode τ a
  let g := decode τ a
  have mf : Measurable f := (RateCoordinates.measurableEncode τ).sub_const _
  have mg : Measurable g := (RateCoordinates.measurableDecode τ).comp (measurable_id.add_const _)
  have gf (k : ℝ) : g (f k)=k := by simp [f,g,encode,decode,RateCoordinates.decodeEncode tp]
  have fg (y : ℝ) (hy : -a<y) : f (g y)=y := by
    simp [f,g,encode,decode,RateCoordinates.encodeDecode tp (show 0<y+a by linarith)]
  have fs (k : ℝ) (hk : 0≤k) : f k∈Ioc (-a) (1-a) := by
    have e := RateCoordinates.imagePhysical tp hk
    exact ⟨by dsimp [f,encode];linarith only [e.1],sub_le_sub_right e.2 _⟩
  have gs (y : ℝ) (hy : y∈Ioc (-a) (1-a)) : 0≤g y :=
    RateCoordinates.inversePhysical tp ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have inc (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ℝ→ℝ) (em : Measurable e) (k : ℝ) :
      μ.real {k}≤(μ.map e).real {e k} := by
    rw [measureReal_def,measureReal_def,Measure.map_apply em (measurableSet_singleton _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (singleton_subset_iff.mpr (mem_singleton _)))
  ext x;constructor
  · rintro ⟨μ,pr,s,m,rfl⟩;letI := pr
    refine ⟨μ.map f,isProbabilityMeasure_map mf.aemeasurable,?_,m.trans (inc μ f mf q),?_⟩
    · exact (ae_map_iff mf.aemeasurable measurableSet_Ioc).2 (s.mono fs)
    · rw [integral_map mf.aemeasurable ct.aestronglyMeasurable];rfl
  · rintro ⟨μ,pr,s,m,rfl⟩;letI := pr
    refine ⟨μ.map g,isProbabilityMeasure_map mg.aemeasurable,?_,?_,?_⟩
    · exact (ae_map_iff mg.aemeasurable measurableSet_Ici).2 (s.mono gs)
    · simpa only [gf] using m.trans (inc μ g mg (f q))
    · rw [integral_map mg.aemeasurable (ct.measurable.comp mf).aestronglyMeasurable]
      exact integral_congr_ae (s.mono (fun y hy=>show T y=T (f (g y)) by rw [fg y hy.1]))

/-- Whitened raw residual vector for the three readings at τ, 2τ, 3τ,
centred at the reference survival a. -/
def raw (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (τ a k : ℝ) := W
  ![Real.exp (-τ*k)-a,Real.exp (-(2*τ)*k)-a^2,Real.exp (-(3*τ)*k)-a^3]

def u (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (a : ℝ) := W ![1,2*a,3*a^2]
def v (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (a : ℝ) := W ![0,1,3*a]
def w (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) := W ![0,0,1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reading (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (τ a : ℝ) :
    raw W τ a=curve (u W a) (v W a) (w W) ∘ encode τ a := by
  funext k
  unfold raw curve u v w encode RateCoordinates.encode Function.comp
  dsimp only
  rw [←map_smul,←map_smul,←map_smul,←map_add,←map_add]
  apply congrArg W
  have ep (j : ℕ) : Real.exp (-((j:ℝ)*τ)*k)=Real.exp (-(τ*k))^j := by
    rw [←Real.exp_nat_mul];congr 1;ring
  have two := ep 2
  have three := ep 3
  norm_num at two three
  simp only [neg_mul] at *
  rw [two,three]
  ext i
  fin_cases i <;> simp [Pi.smul_apply] <;> ring

theorem exact (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (a : ℝ) {τ q lam : ℝ}
    (tp : 0<τ) (qpos : 0≤q) (lp : 0<lam) (la : lam<1) (hn : encode τ a q≠0) :
    let T := curve (u W a) (v W a) (w W)
    let h := encode τ a q
    ∃l∈({-a,1-a}:Set ℝ),∃s∈Icc (-a) (1-a),
      branch T lam h l s ∈ means T (Icc (-a) (1-a)) h lam ∧
      ‖branch T lam h l s‖=infDist 0 (means (raw W τ a) (Ici 0) q lam) ∧
      ∀e∈({-a,1-a}:Set ℝ),∀t∈Icc (-a) (1-a),‖branch T lam h l s‖^2≤‖branch T lam h e t‖^2 := by
  let second : E→ₗ[ℝ]ℝ := ((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 1)-
    (2*a) • (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0)).comp W.symm.toLinearMap
  have su : second (u W a)=0 := by simp [second,u]
  have sv : second (v W a)=1 := by simp [second,v]
  have sw : second (w W)=0 := by simp [second,w]
  let T := curve (u W a) (v W a) (w W)
  have ct : Continuous T := by unfold T curve;fun_prop
  have ph := RateCoordinates.imagePhysical tp qpos
  have hh : encode τ a q ∈ Ioc (-a) (1-a) := ⟨by unfold encode;linarith only [ph.1],sub_le_sub_right ph.2 _⟩
  have m := CubicPhysical.exact (u W a) (v W a) (w W) second su sv sw lp la hn hh
  rw [reading,coordinate T ct tp]
  exact m

end CubicRates
#print axioms CubicRates.exact

