import OddResponse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OddWeighted

def beta (l : ℝ) := l/(1-l)
def root (l : ℝ) := (beta l)^((3:ℝ)⁻¹)
def radius (l : ℝ) := min 1 (root l)⁻¹

def fits (l h : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, |t|≤1) ∧ l≤μ.real {h}
def dist (μ : Measure ℝ) := Real.sqrt (OddResponse.risk 3 μ)
def values (l h : ℝ) : Set ℝ := {s | ∃μ : Measure ℝ, fits l h μ ∧ s=dist μ}
def gap (l h : ℝ) := sInf (values l h)

lemma pos {l : ℝ} (a : 0<l) (b : l<1) : 0<beta l := div_pos a (sub_pos.mpr b)
lemma weights {l : ℝ} (b : l<1) : (1-l)*beta l=l := by unfold beta; field_simp [(sub_pos.mpr b).ne']
lemma weightSquare {l : ℝ} (b : l<1) (v : ℝ) :
    l*(v+beta l*v)^2-(beta l*v)^2=beta l*v^2 := by
  unfold beta; field_simp [(sub_pos.mpr b).ne']; ring
lemma root_pos {l : ℝ} (a : 0<l) (b : l<1) : 0<root l := Real.rpow_pos_of_pos (pos a b) _
lemma radius_pos {l : ℝ} (a : 0<l) (b : l<1) : 0<radius l :=
  lt_min zero_lt_one (inv_pos.mpr (root_pos a b))
lemma root_cube {l : ℝ} (a : 0<l) (b : l<1) : (root l)^3=beta l :=
  Real.rpow_inv_natCast_pow (pos a b).le (by decide : (3:ℕ)≠0)

/-- Integrating a positive quadratic on the physical cubic response gives a
supporting halfspace for the two Euclidean readings. -/
theorem halfspace {l h : ℝ} {μ : Measure ℝ} (b : l<1) (hs : fits l h μ) :
    beta l*h^6 ≤ (∫t,t^6 ∂μ) + 2*beta l*h^3*(∫t,t^3 ∂μ) := by
  obtain ⟨pr,supp,mass⟩ := hs; letI := pr
  have hi (j : ℕ) : Integrable (fun t : ℝ=>t^j) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow j).aestronglyMeasurable
    filter_upwards [supp] with t ht
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_one₀ (abs_nonneg t) ht
  let k := beta l*h^3
  have lin := (hi 3).const_mul (2*k)
  have up := integral_mono
    ((integrable_const ((h^3+k)^2)).indicator (measurableSet_singleton h))
    (((hi 6).add lin).add (integrable_const (k^2)))
    (fun t => by
      by_cases e : t=h
      · subst t; simp; ring_nf; rfl
      · simp [e,Set.indicator_of_not_mem]; nlinarith [sq_nonneg (t^3+k)])
  rw [integral_indicator_const _ (measurableSet_singleton h)] at up
  change μ.real {h} • (h^3+k)^2 ≤ ∫t,(t^6+2*k*t^3)+k^2 ∂μ at up
  have sumi : Integrable (fun t : ℝ=>t^6+2*k*t^3) μ := (hi 6).add lin
  rw [integral_add sumi (integrable_const _),integral_add (hi 6) lin,
    integral_const_mul,integral_const] at up
  simp only [smul_eq_mul,measureReal_univ_eq_one,one_mul] at up
  have e := weightSquare b (h^3)
  change l*(h^3+k)^2-k^2=beta l*(h^3)^2 at e
  change _≤_+2*(beta l)*h^3*_ 
  calc beta l*h^6 = beta l*(h^3)^2 := by ring
       _ ≤ (∫t,t^6 ∂μ)+ (2*k)*(∫t,t^3 ∂μ) := by
         linarith only [mul_le_mul_of_nonneg_right mass (sq_nonneg (h^3+k)),up,e]
       _ = _ := by dsimp [k]; ring

theorem lower {l h : ℝ} {μ : Measure ℝ} (a : 0<l) (b : l<1) (hs : fits l h μ) :
    beta l*h^6 / Real.sqrt (1+4*(beta l)^2*h^6) ≤ dist μ := by
  let u := ∫t,t^3 ∂μ
  let v := ∫t,t^6 ∂μ
  let β := beta l
  have hβ : 0<β := pos a b
  have pb : 0<1+4*β^2*h^6 := by positivity
  have h0 : 0≤β*h^6 := by positivity
  have s : β*h^6≤v+2*β*h^3*u := halfspace b hs
  have s2 := pow_le_pow_left₀ h0 s 2
  have cb : (β*h^6)^2 ≤ (u^2+v^2)*(1+4*β^2*h^6) := by
    nlinarith only [s2,sq_nonneg (u-2*β*h^3*v)]
  have risk : OddResponse.risk 3 μ=u^2+v^2 := by
    simp only [u,v,OddResponse.risk,←pow_mul]
  change β*h^6/Real.sqrt _≤Real.sqrt _
  rw [risk]; apply (div_le_iff₀ (Real.sqrt_pos.mpr pb)).mpr
  have sprod := Real.sqrt_le_sqrt cb
  simpa only [Real.sqrt_sq h0,Real.sqrt_mul (by positivity : 0≤u^2+v^2)] using sprod

/-- The second physical site is −β^(1/3)h. Its transformed signal is exactly
−βh³, even when the nonzero displacement h is negative. -/
theorem witness {l h : ℝ} (a : 0<l) (b : l<1) (hh : |h|≤radius l) :
    beta l*h^6 ∈ values l h := by
  let y := -(root l)*h
  let μ := TwoReadings.pairLaw l h y
  have rp := root_pos a b
  have yh : |y|≤1 := by
    have m := mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) rp.le
    rw [mul_inv_cancel₀ rp.ne'] at m
    simpa [y,abs_mul,abs_of_pos rp] using m
  have h3 : y^3= -(beta l)*h^3 := by dsimp [y]; rw [mul_pow]; ring_nf; rw [root_cube a b]; ring
  have hfit : fits l h μ := by
    refine ⟨TwoReadings.pairProbability _ _ _ a.le b.le,?_,?_⟩
    · filter_upwards [TwoReadings.pairSupport l h y] with x hx
      rcases hx with rfl|rfl
      · exact hh.trans (min_le_left _ _)
      · exact yh
    · by_cases he : y=h
      · dsimp [μ]; rw [he]; simp [measureReal_def,TwoReadings.pairLaw,Measure.add_apply,
          ←ENNReal.ofReal_add a.le (sub_nonneg.mpr b.le),b.le]
      · exact (TwoReadings.pairAnchor l h y a.le he).ge
  have m1 : l*h^3+(1-l)*y^3=0 := by rw [h3]; linear_combination -(h^3)*(weights b)
  have m2 : l*(h^3)^2+(1-l)*(y^3)^2=beta l*h^6 := by
    rw [h3]; unfold beta; field_simp [(sub_pos.mpr b).ne']; ring
  refine ⟨μ,hfit,?_⟩
  simp only [dist,OddResponse.risk,μ,TwoReadings.pairIntegral _ _ _ _ a.le b.le,m1,m2,zero_pow
    (by decide : 2≠0),zero_add,Real.sqrt_sq (mul_nonneg (pos a b).le (by positivity : 0≤h^6))]

theorem bracket {l h : ℝ} (a : 0<l) (b : l<1) (hh : |h|≤radius l) :
    beta l*h^6/Real.sqrt (1+4*(beta l)^2*h^6) ≤ gap l h ∧ gap l h ≤ beta l*h^6 := by
  have lo : ∀s∈values l h,beta l*h^6/Real.sqrt (1+4*(beta l)^2*h^6) ≤s := by
    rintro _ ⟨μ,hf,rfl⟩; exact lower a b hf
  have hi := witness a b hh
  exact ⟨le_csInf ⟨_,hi⟩ lo,csInf_le ⟨_,lo⟩ hi⟩

/-- Finite physical error in the leading distance; in particular the relative
error for positive probes is at most 2β²h⁶. -/
theorem error {l h : ℝ} (a : 0<l) (b : l<1) (hh : |h|≤radius l) :
    0≤beta l*h^6-gap l h ∧ beta l*h^6-gap l h≤2*(beta l)^3*h^12 := by
  let β:=beta l
  let x:=4*β^2*h^6
  let s:=Real.sqrt (1+x)
  have hx : 0≤x := by dsimp [x]; positivity
  have hs : 1≤s := by dsimp [s]; exact Real.one_le_sqrt.mpr (by linarith)
  have sp : 0<s := zero_lt_one.trans_le hs
  have hs2 : s^2=1+x := Real.sq_sqrt (by linarith)
  have sm : (s-1)/s≤x/2 := (div_le_self (sub_nonneg.mpr hs) hs).trans
    (by nlinarith only [hs2,sq_nonneg (s-1)])
  obtain ⟨lb,ub⟩ := bracket a b hh
  have nn : 0≤β*h^6 := mul_nonneg (pos a b).le (by positivity)
  refine ⟨sub_nonneg.mpr ub,?_⟩
  calc β*h^6-gap l h ≤ β*h^6-(β*h^6)/s := sub_le_sub_left lb _
       _ = β*h^6*((s-1)/s) := by field_simp; ring
       _ ≤ β*h^6*(x/2) := mul_le_mul_of_nonneg_left sm nn
       _ = _ := by dsimp [x,β]; ring

/-- Positive three-site collocation test for the ordinary Chebyshev system.
The physical coordinate can be zero, where the first derivative degenerates. -/
theorem chebyshev {a b c : ℝ} (ab : a<b) (bc : b<c) :
    let K : Matrix (Fin 3) (Fin 3) ℝ := !![1,a^3,a^6; 1,b^3,b^6; 1,c^3,c^6]
    K.det=(b^3-a^3)*(c^3-a^3)*(c^3-b^3) ∧ 0<K.det := by
  dsimp only
  have eq : (!![1,a^3,a^6; 1,b^3,b^6; 1,c^3,c^6] : Matrix (Fin 3) (Fin 3) ℝ).det =
      (b^3-a^3)*(c^3-a^3)*(c^3-b^3) := by
    rw [Matrix.det_fin_three]
    simp; ring
  have mono : StrictMono (fun t : ℝ=>t^3) := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow
  exact ⟨eq,eq.symm ▸ mul_pos (mul_pos (sub_pos.mpr (mono ab))
    (sub_pos.mpr (mono (ab.trans bc)))) (sub_pos.mpr (mono bc))⟩

end OddWeighted