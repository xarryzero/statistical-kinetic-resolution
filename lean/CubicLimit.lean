import ConeExample
open Filter MeasureTheory Set Topology
namespace CubicLimit
open CubicCone
noncomputable section

def risk (x y z : ℝ) := x^2 + (y-4*z)^2 + z^2
def region (h : ℝ) : Set ℝ :=
  {v | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ y ∂μ, y ∈ Ioc (-(1:ℝ)/2) (1/2)) ∧
    1/2 ≤ μ.real {h} ∧ v=risk (∫ y,y ∂μ) (∫ y,y^2 ∂μ) (∫ y,y^3 ∂μ)}

def denom (s : ℝ) := (k₁ (-2) s)^2 + (k₂ (-2) s)^2 + (k₃ 4 (-2) s)^2
def mass (h : ℝ) := 16/5*h^2
def ratio (h : ℝ) := -(1+(16/5)*h)/(1-2*mass h)
def witness (h : ℝ) := (ENNReal.ofReal (1/2)) • Measure.dirac h +
  (ENNReal.ofReal (1/2-mass h)) • Measure.dirac (h*ratio h) +
  (ENNReal.ofReal (mass h)) • Measure.dirac ((1:ℝ)/2)

theorem raw_cauchy (a b c x y z : ℝ) : (a*x+b*y+c*z)^2 ≤
    (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]

theorem lower {h v : ℝ} (hv : v ∈ region h) (hh : h ∈ Icc (-(1:ℝ)/2) (1/2))
    (hs : 0 ≤ 1-4*h) :
    (h^2*(1-4*h))^2 ≤ denom (-h) * v := by
  obtain ⟨μ,hp,hy,ha,rfl⟩ := hv
  letI := hp
  have m := measure_certificate (μ:=μ) 4 (-h) (d:=-2) (by constructor <;> norm_num)
    hh (hy.mono (fun _ hx => ⟨hx.1.le,hx.2⟩)) ha
  have id : (1/2:ℝ)*certificate (-2) (-h) h-(-h)^2=h^2*(1-4*h) := by
    dsimp [certificate]; ring
  rw [id] at m
  apply (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hs) m 2).trans
  exact raw_cauchy _ _ _ _ _ _

theorem witness_integral {h : ℝ} (hi : mass h ≤ 1/2) (f : ℝ → ℝ) :
    (∫ y,f y ∂witness h) =
      (1/2)*f h + (1/2-mass h)*f (h*ratio h) + mass h*f (1/2) := by
  have hp : 0≤mass h := by dsimp [mass]; positivity
  have int (p x : ℝ) : Integrable f ((ENNReal.ofReal p) • Measure.dirac x) :=
    (integrable_dirac (f:=f) (a:=x)).smul_measure (by simp)
  rw [witness, integral_add_measure ((int _ _).add_measure (int _ _)) (int _ _),
    integral_add_measure (int _ _) (int _ _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hi),ENNReal.toReal_ofReal (show (0:ℝ)≤1/2 by norm_num)]

theorem witness_ok {h : ℝ} (hm : mass h < 1/2)
    (hh : h ∈ Ioc (-(1:ℝ)/2) (1/2)) (hs : h*ratio h ∈ Ioc (-(1:ℝ)/2) (1/2)) :
    IsProbabilityMeasure (witness h) ∧
      (∀ᵐ y ∂witness h, y ∈ Ioc (-(1:ℝ)/2) (1/2)) ∧ 1/2≤(witness h).real {h} := by
  have h1 : (0:ℝ)≤1/2 := by norm_num
  have h2 : 0≤1/2-mass h := sub_nonneg.mpr hm.le
  have h3 : 0≤mass h := by dsimp [mass]; positivity
  have h12 : (0:ℝ)≤1/2+(1/2-mass h) := add_nonneg h1 h2
  constructor
  · constructor
    simp only [witness, Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one, ← ENNReal.ofReal_add h1 h2,
      ← ENNReal.ofReal_add h12 h3]
    norm_num; ring
  constructor
  · rw [witness,ae_add_measure_iff,ae_add_measure_iff]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) <;>
      simp only [ae_dirac_eq, Filter.eventually_pure] <;> first | exact hh | exact hs | constructor <;> norm_num
  · have df (w z : ℝ) : (ENNReal.ofReal w • Measure.dirac z) {h} ≠ ⊤ := by
      by_cases hz : z=h <;> simp [Measure.smul_apply, Measure.dirac_apply',
        measurableSet_singleton, hz]
    rw [measureReal_def,witness,Measure.add_apply,Measure.add_apply]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨df _ _,df _ _⟩) (df _ _),
      ENNReal.toReal_add (df _ _) (df _ _)]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_singleton _),
      smul_eq_mul,mul_one, ENNReal.toReal_ofReal h1]
    linarith only [@ENNReal.toReal_nonneg ((ENNReal.ofReal (1/2-mass h)) * (Measure.dirac (h*ratio h)) {h}), @ENNReal.toReal_nonneg ((ENNReal.ofReal (mass h)) * (Measure.dirac (1/2 : ℝ)) {h})]
def m2 (h : ℝ) := 1/2 + (1/2-mass h)*(ratio h)^2 + 4/5
def m3 (h : ℝ) := h/2 + (1/2-mass h)*h*(ratio h)^3 + 2/5
def U (h : ℝ) := (m2 h-4*m3 h)^2+(m3 h)^2

theorem upper {h : ℝ} (hm : mass h < 1/2) (hh : h ∈ Ioc (-(1:ℝ)/2) (1/2))
    (hs : h*ratio h ∈ Ioc (-(1:ℝ)/2) (1/2)) :
    (h^4)*(U h) ∈ region h := by
  refine ⟨witness h,(witness_ok hm hh hs).1,(witness_ok hm hh hs).2.1,
    (witness_ok hm hh hs).2.2,?_⟩
  rw [witness_integral hm.le,witness_integral hm.le,witness_integral hm.le]
  have nn : 1-2*mass h ≠ 0 := by linarith
  have e1 : (1/2)*h+(1/2-mass h)*(h*ratio h)+mass h*(1/2)=0 := by
    dsimp [ratio]; field_simp [nn]; dsimp [mass]; ring
  have e2 : (1/2)*h^2+(1/2-mass h)*(h*ratio h)^2+mass h*(1/2)^2=h^2*m2 h := by
    dsimp [m2,mass]; ring
  have e3 : (1/2)*h^3+(1/2-mass h)*(h*ratio h)^3+mass h*(1/2)^3=h^2*m3 h := by
    dsimp [m3,mass]; ring
  change _=risk _ _ _
  rw [e1,e2,e3]
  dsimp [risk,U]; ring

theorem cubic_collision {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ n,h n ≠ 0) :
    Tendsto (fun n => sInf (region (h n))/(h n)^4) atTop (𝓝 (1/5 : ℝ)) := by
  have hm : ContinuousAt mass 0 := by unfold mass; fun_prop
  have hr : ContinuousAt ratio 0 := by
    unfold ratio mass; fun_prop (disch := norm_num)
  have hu : ContinuousAt U 0 := by
    unfold U m2 m3; fun_prop
  have hd : ContinuousAt (fun h => denom (-h)) 0 := by
    dsimp [denom,k₁,k₂,k₃]; fun_prop
  let L := fun h : ℝ => (1-4*h)^2/denom (-h)
  have hl : ContinuousAt L 0 := by
    unfold L; apply ContinuousAt.div _ hd
    · norm_num [denom,k₁,k₂,k₃]
    · fun_prop
  have hL : Tendsto (fun n => L (h n)) atTop (𝓝 (1/5 : ℝ)) := by
    convert hl.tendsto.comp hh using 1; norm_num [L,denom,k₁,k₂,k₃]
  have hU : Tendsto (fun n => U (h n)) atTop (𝓝 (1/5 : ℝ)) := by
    convert hu.tendsto.comp hh using 1; norm_num [U,m2,m3,mass,ratio]
  have hmass : Tendsto (fun n => mass (h n)) atTop (𝓝 0) := by
    simpa [mass] using hm.tendsto.comp hh
  have hnode : Tendsto (fun n => h n*ratio (h n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hh.mul (hr.tendsto.comp hh)
  have hden : Tendsto (fun n => denom (-h n)) atTop (𝓝 5) := by
    convert hd.tendsto.comp hh using 1; norm_num [denom,k₁,k₂,k₃]
  have ev : ∀ᶠ n in atTop, L (h n) ≤ sInf (region (h n))/(h n)^4 ∧
      sInf (region (h n))/(h n)^4 ≤ U (h n) := by
    filter_upwards [hh.eventually_const_lt (show -(1:ℝ)/2<0 by norm_num),
      hh.eventually_lt_const (show (0:ℝ)<1/4 by norm_num), hmass.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
      hnode.eventually_const_lt (show -(1:ℝ)/2<0 by norm_num),
      hnode.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
      hden.eventually_const_lt (show (0:ℝ)<5 by norm_num)] with n hs ht hsmall hs1 hs2 hpositive
    have hquart : 0 < (h n)^4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero 2 (hn n))
    have hz : h n ∈ Ioc (-(1:ℝ)/2) (1/2) := ⟨hs,by linarith⟩
    have hmember := upper hsmall hz ⟨hs1,hs2.le⟩
    have lb : ∀ v ∈ region (h n), L (h n)*(h n)^4 ≤ v := by
      intro v hv
      have raw := lower hv ⟨hz.1.le,hz.2⟩ (by linarith : 0≤1-4*h n)
      dsimp [L]
      rw [div_mul_eq_mul_div,div_le_iff₀ hpositive]
      nlinarith only [raw]
    constructor
    · exact (le_div_iff₀ hquart).mpr (le_csInf ⟨_,hmember⟩ lb)
    · apply (div_le_iff₀ hquart).mpr
      rw [mul_comm]
      exact csInf_le ⟨_,lb⟩ hmember
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (ev.mono (fun _ p => p.1)) (ev.mono (fun _ p => p.2))

end
end CubicLimit
#print axioms CubicLimit.cubic_collision

