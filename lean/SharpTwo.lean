import TwoReadings

/-! A finite Gaussian separation bracket for sampling times t, 2t in the survival
coordinate y = exp (-t k).  The parameter h is in this coordinate. -/

namespace SharpTwo
open MeasureTheory Set
noncomputable section

def Admissible (μ : Measure ℝ) (z a : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ Ioc (0:ℝ) 1) ∧ a ≤ μ.real {z}

def energy (A B C x y : ℝ) := (C*x^2 - 2*B*x*y + A*y^2)/(A*C-B^2)
def det (A B C : ℝ) := A*C-B^2
def var (A B C p : ℝ) := C-2*B*p + A*p^2
def odds (a : ℝ) := a/(1-a)
def slope (x h a : ℝ) := 2*(x-odds a*h)
def intercept (h a : ℝ) := odds a*h^2
def shift (A B C p R : ℝ) := R*(B-A*p)/(var A B C p)

def risks (A B C x h a : ℝ) : Set ℝ :=
  {q | ∃ μ : Measure ℝ, Admissible μ (x+h) a ∧
     q = energy A B C ((∫ y, y ∂μ)-x) ((∫ y, y^2 ∂μ)-x^2)}

/-- Quadratic polynomials majorize the cost of the prescribed atom, for every
background probability, including singular and continuous backgrounds. -/
theorem atom_polynomial {μ : Measure ℝ} {z a : ℝ}
    (hm : Admissible μ z a) (b : ℝ) :
    a*(z-b)^2 ≤ (∫ y, y^2 ∂μ) - 2*b*(∫ y,y ∂μ) + b^2 := by
  obtain ⟨hp,hs,ha⟩ := hm
  letI := hp
  have hi : Integrable (fun t : ℝ => t) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable
    filter_upwards [hs] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg ht.1.le] using ht.2
  have hj : Integrable (fun t : ℝ => t^2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow 2).aestronglyMeasurable
    filter_upwards [hs] with t ht
    change ‖t^2‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.1.le ht.2
  have hlin := hi.const_mul (2*b)
  have up := integral_mono
    ((integrable_const ((z-b)^2)).indicator (measurableSet_singleton z))
    ((hj.sub hlin).add (integrable_const (b^2)))
    (fun t => by
      by_cases h : t=z
      · subst t; simp; ring_nf; rfl
      · simp [h,Set.indicator_of_not_mem]; nlinarith [sq_nonneg (t-b)])
  rw [integral_indicator_const _ (measurableSet_singleton z)] at up
  change μ.real {z} • (z-b)^2 ≤ ∫ t, (t^2-(2*b)*t)+b^2 ∂μ at up
  have hd : Integrable (fun t : ℝ => t^2-2*b*t) μ := hj.sub hlin
  rw [integral_add hd (integrable_const _),
      integral_sub hj hlin, integral_const_mul, integral_const] at up
  simp [smul_eq_mul, measureReal_def] at up
  rw [← measureReal_def] at up
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans up

theorem halfspace {μ : Measure ℝ} {x h a : ℝ} (hm : Admissible μ (x+h) a)
    (ha : a < 1) :
    intercept h a ≤ ((∫ y,y^2 ∂μ)-x^2) - slope x h a*((∫ y,y ∂μ)-x) := by
  have v := atom_polynomial hm (x-odds a*h)
  have alg : a*((x+h)-(x-odds a*h))^2 - (x-odds a*h)^2 =
      intercept h a + x^2 - slope x h a*x := by
    dsimp [odds,intercept,slope]
    field_simp [(sub_pos.mpr ha).ne']
    ring
  unfold slope at *
  linarith only [v,alg]

theorem var_pos {A B C : ℝ} (hA : 0<A) (hD : 0 < det A B C) (p : ℝ) :
    0 < var A B C p := by
  have h : 0 < A * var A B C p := by
    dsimp [det,var] at *
    nlinarith only [sq_nonneg (A*p-B),hD]
  exact pos_of_mul_pos_right h hA.le

theorem dual_energy {A B C p R u v : ℝ} (hA : 0<A) (hD : 0<det A B C)
    (hR : 0≤R) (hv : R ≤ v-p*u) :
    R^2 / var A B C p ≤ energy A B C u v := by
  have hV := var_pos hA hD p
  have hsq : R^2 ≤ (v-p*u)^2 := pow_le_pow_left₀ hR hv 2
  apply (div_le_div_of_nonneg_right hsq hV.le).trans
  unfold energy
  change (v-p*u)^2 / var A B C p ≤ (C*u^2-2*B*u*v+A*v^2)/det A B C
  rw [div_le_div_iff₀ hV hD]
  dsimp [var,det] at *
  nlinarith only [sq_nonneg ((C-B*p)*u + (A*p-B)*v)]

/-- Identity for the energy of the normal projection plus a curvature displacement. -/
theorem lifted_energy {A B C p R e : ℝ} (hA : 0<A) (hD : 0<det A B C) :
    energy A B C (shift A B C p R) (p*shift A B C p R+R+e) =
      R^2/(var A B C p) + 2*R*e/(var A B C p) + A*e^2/(det A B C) := by
  have hV := var_pos hA hD p
  dsimp [energy,shift,det,var] at *
  field_simp [hD.ne',hV.ne']
  ring

theorem pair_admissible {a z y : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hz : z ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    Admissible (TwoReadings.pairLaw a z y) z a := by
  refine ⟨TwoReadings.pairProbability _ _ _ ha ha'.le,?_,?_⟩
  · filter_upwards [TwoReadings.pairSupport a z y] with u hu
    rcases hu with h | h <;> subst u <;> assumption
  · by_cases h : y=z
    · subst y
      simp [TwoReadings.pairLaw,measureReal_def,Measure.dirac_apply',measurableSet_singleton,
        ← ENNReal.ofReal_add ha (sub_nonneg.mpr ha'.le),ha'.le]
    · exact (TwoReadings.pairAnchor a z y ha h).ge

theorem two_atom_coordinates {a x h u : ℝ} (ha : 0≤a) (ha' : a<1) :
    let y := x+(u-a*h)/(1-a)
    let μ := TwoReadings.pairLaw a (x+h) y
    ((∫ v,v ∂μ)-x) = u ∧
    ((∫ v,v^2 ∂μ)-x^2) = slope x h a*u+intercept h a+(1+odds a)*u^2 := by
  dsimp only
  rw [TwoReadings.pairIntegral _ _ _ _ ha ha'.le,TwoReadings.pairIntegral _ _ _ _ ha ha'.le]
  dsimp [slope,intercept,odds]
  constructor <;> field_simp [(sub_pos.mpr ha').ne'] <;> ring

/-- The squared separation has a computable lower and upper bound over all
finite-rate survival laws.  The upper endpoint is realized by the specified pair. -/
theorem sharp_bracket {A B C x h a : ℝ}
    (hA : 0<A) (hD : 0<det A B C) (ha : 0≤a) (ha' : a<1)
    (hz : x+h ∈ Ioc (0:ℝ) 1) :
    let p := slope x h a
    let R := intercept h a
    let u := shift A B C p R
    let e := (1+odds a)*u^2
    let y := x+(u-a*h)/(1-a)
    y ∈ Ioc (0:ℝ) 1 →
      let L := R^2/(var A B C p)
      let U := L+2*R*e/(var A B C p)+A*e^2/(det A B C)
      U ∈ risks A B C x h a ∧
      L ≤ sInf (risks A B C x h a) ∧ sInf (risks A B C x h a) ≤ U := by
  intro p R u e y hy L U
  have hR : 0≤R := mul_nonneg (div_nonneg ha (sub_pos.mpr ha').le) (sq_nonneg _)
  have hlow : ∀ v ∈ risks A B C x h a, L ≤ v := by
    rintro v ⟨μ,hm,rfl⟩
    exact dual_energy hA hD hR (halfspace hm ha')
  have hmem : U ∈ risks A B C x h a := by
    refine ⟨TwoReadings.pairLaw a (x+h) y,pair_admissible ha ha' hz hy,?_⟩
    have eqs := two_atom_coordinates (x:=x) (h:=h) (u:=u) ha ha'
    change U = energy A B C _ _
    rw [show ((∫ v,v ∂TwoReadings.pairLaw a (x+h) y)-x) = u from eqs.1,
        show ((∫ v,v^2 ∂TwoReadings.pairLaw a (x+h) y)-x^2) = p*u+R+e from eqs.2]
    exact (lifted_energy (p:=p) (R:=R) (e:=e) hA hD).symm
  exact ⟨hmem, le_csInf ⟨U,hmem⟩ hlow, csInf_le ⟨L,hlow⟩ hmem⟩

end
end SharpTwo
#print axioms SharpTwo.sharp_bracket

