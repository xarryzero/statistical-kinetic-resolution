import SharpTwo

namespace CubicCone
open MeasureTheory Set
noncomputable section

def certificate (d s y : ℝ) := (1+d*y)*(y-s)^2

def k₁ (d s : ℝ) := -2*s+d*s^2
def k₂ (d s : ℝ) := 1-2*d*s
def k₃ (c d s : ℝ) := d+c*k₂ d s

theorem factorization (c d s y : ℝ) :
    k₁ d s*y + k₂ d s*(y^2-c*y^3) + k₃ c d s*y^3 =
      certificate d s y - s^2 := by
  dsimp [k₁,k₂,k₃,certificate]; ring

theorem certificate_nonnegative {d y : ℝ} (hd : d ∈ Icc (-2:ℝ) 2)
    (hy : y ∈ Icc (-(1:ℝ)/2) (1/2)) (s : ℝ) : 0 ≤ certificate d s y := by
  apply mul_nonneg _ (sq_nonneg _)
  rcases le_total 0 y with hyp | hyn
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hd.1) hyp, hy.2]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hyn (sub_nonneg.mpr hd.2), hy.1]

theorem allowed_coefficients (d : ℝ) :
    (∀ y ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ certificate d 0 y) ↔ d ∈ Icc (-2:ℝ) 2 := by
  constructor
  · intro h
    have h1 := h (1/2) (by constructor <;> norm_num)
    have h2 := h (-(1/2)) (by constructor <;> norm_num)
    dsimp [certificate] at h1 h2
    constructor <;> linarith
  · exact fun hd y hy => certificate_nonnegative hd hy 0

/-- Squared optimal certificate norm with fixed quadratic coefficient one. -/
theorem optimized_certificate (c : ℝ) :
    IsLeast {v : ℝ | ∃ d, (∀ y ∈ Icc (-(1:ℝ)/2) (1/2), 0≤certificate d 0 y) ∧
      v = 1+(c+d)^2} (1+(max 0 (|c|-2))^2) := by
  by_cases pos : 2 ≤ c
  · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    constructor
    · refine ⟨-2,(allowed_coefficients _).2 (by constructor <;> norm_num),?_⟩; ring
    · rintro v ⟨d,hd,rfl⟩
      have hh := ((allowed_coefficients d).mp hd).1
      nlinarith only [mul_nonneg (show 0≤d+2 by linarith)
        (show 0≤(c+d)+(c-2) by linarith)]
  · by_cases neg : c ≤ -2
    · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
      constructor
      · refine ⟨2,(allowed_coefficients _).2 (by constructor <;> norm_num),?_⟩; ring
      · rintro v ⟨d,hd,rfl⟩
        have hh := ((allowed_coefficients d).mp hd).2
        nlinarith only [mul_nonneg (show 0≤2-d by linarith)
          (show 0≤-(c+d)-(c+2) by linarith)]
    · have hc : |c|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [max_eq_left (by linarith)]
      constructor
      · refine ⟨-c,(allowed_coefficients _).2 (by constructor <;> linarith),?_⟩; ring
      · rintro v ⟨d,_,rfl⟩; nlinarith [sq_nonneg (c+d)]

theorem endpoint_ray :
    IsLeast {v : ℝ | ∃ x : ℝ, 0≤x ∧ v=(1-x)^2+(x/2)^2} (1/5 : ℝ) := by
  refine ⟨⟨4/5,by norm_num,by norm_num⟩,?_⟩
  rintro v ⟨x,_,rfl⟩
  nlinarith [sq_nonneg (5*x-4)]

theorem moving_query_value {a : ℝ} (ha : a<1) (h d : ℝ) :
    let B := SharpTwo.odds a
    a*certificate d (-B*h) h-(-B*h)^2 =
      B*h^2+d*a*h^3/(1-a)^2 := by
  dsimp [certificate,SharpTwo.odds]
  field_simp [(sub_pos.mpr ha).ne']; ring

/-- All physically supported probabilities, at arbitrary finite displacement:
the integrated polynomial is an actual global certificate. -/
theorem measure_certificate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h d : ℝ} (c s : ℝ) (hd : d ∈ Icc (-2:ℝ) 2)
    (hh : h ∈ Icc (-(1:ℝ)/2) (1/2))
    (hs : ∀ᵐ y ∂μ, y ∈ Icc (-(1:ℝ)/2) (1/2)) (ha : a ≤ μ.real {h}) :
    a * certificate d s h - s^2 ≤
      k₁ d s * (∫ y,y ∂μ) + k₂ d s * ((∫ y,y^2 ∂μ)-c*(∫ y,y^3 ∂μ)) +
      k₃ c d s * (∫ y,y^3 ∂μ) := by
  have ipow (n : ℕ) : Integrable (fun y : ℝ => y^n) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow n).aestronglyMeasurable
    filter_upwards [hs] with y hy
    change ‖y^n‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have ia : Integrable (fun y : ℝ => k₁ d s*y) μ := by
    simpa using (ipow 1).const_mul (k₁ d s)
  have ib := (ipow 2).const_mul (k₂ d s)
  have ic := (ipow 3).const_mul d
  let f := fun y : ℝ => ((k₁ d s*y+k₂ d s*y^2)+d*y^3)+s^2
  have hf : Integrable f μ := ((ia.add ib).add ic).add (integrable_const _)
  have eqf (y : ℝ) : f y = certificate d s y := by
    dsimp [f,k₁,k₂,certificate]; ring
  have bound := integral_mono_ae
    ((integrable_const (certificate d s h)).indicator (measurableSet_singleton h)) hf
    (by
      filter_upwards [hs] with y hy
      by_cases e : y=h
      · subst y; simp [eqf]
      · simp [e,Set.indicator_of_not_mem,eqf,certificate_nonnegative hd hy s])
  rw [integral_indicator_const _ (measurableSet_singleton h)] at bound
  have iab : Integrable (fun y : ℝ => k₁ d s*y + k₂ d s*y^2) μ := ia.add ib
  have iabc : Integrable (fun y : ℝ => (k₁ d s*y + k₂ d s*y^2)+d*y^3) μ := iab.add ic
  dsimp only [f] at bound
  rw [integral_add iabc (integrable_const _),integral_add iab ic,integral_add ia ib,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const] at bound
  simp [smul_eq_mul,measureReal_def] at bound
  rw [← measureReal_def] at bound
  have low := (mul_le_mul_of_nonneg_right ha (certificate_nonnegative hd hh s)).trans bound
  dsimp [k₃]
  linarith only [low]

end
end CubicCone

#print axioms CubicCone.optimized_certificate
#print axioms CubicCone.measure_certificate
#print axioms CubicCone.endpoint_ray

