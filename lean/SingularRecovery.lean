import SingularMetric
open MeasureTheory Set Filter Topology
namespace SingularRecovery
open SingularMetric
noncomputable section

def B (l : ℝ) := l/(1-l)
def H (y : ℝ) := y^2*(1-4*y)
def V (l h : ℝ) := -B l-3*B l*h/(1-l)
def P (l h : ℝ) := (l*(1-4*h)+(1-l)*(V l h)^2*(1-4*h*V l h))/(H (h*V l h)+1/4)
def p (l h : ℝ) := h^2*P l h
def X (l h : ℝ) := -3*B l+P l h*(1/2-h*V l h)
def Y (l h : ℝ) := l+(1-l-p l h)*(V l h)^2+P l h/4
def Z (l h : ℝ) := l*h+(1-l-p l h)*h*(V l h)^3+P l h/8

theorem cancellation {l h : ℝ} (hd : H (h*V l h) + 1/4 ≠ 0) :
    Y l h=4*Z l h := by
  have hp : P l h*(H (h*V l h)+1/4)=l*(1-4*h)+(1-l)*(V l h)^2*(1-4*h*V l h) := by
    unfold P; exact div_mul_cancel₀ _ hd
  dsimp only [Y,Z,p,H] at *
  linarith only [hp]

theorem masses_zero {l : ℝ} (hl : l<1) :
    P l 0=4*B l ∧ X l 0 = - B l ∧ Y l 0=2*B l ∧ Z l 0=B l/2 := by
  unfold X Y Z p P V H B
  have non : 1-l≠0 := (sub_pos.mpr hl).ne'
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

def witness (l h : ℝ) := ENNReal.ofReal l • Measure.dirac h +
    ENNReal.ofReal (1-l-p l h) • Measure.dirac (h*V l h) +
    ENNReal.ofReal (p l h) • Measure.dirac (1/2:ℝ)

def feasible (l h : ℝ) (μ : Measure ℝ) :=
    IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, y∈Ioc (-(1:ℝ)/2) (1/2)) ∧ l≤μ.real {h}

def region (l h e : ℝ) : Set ℝ :=
    {v | ∃ μ : Measure ℝ, feasible l h μ ∧
      v=cost e (∫ y,y ∂μ) (∫ y,y^2 ∂μ) (∫ y,y^3 ∂μ)}

theorem witness_ok {l h : ℝ} (hl : 0≤l) (hp : 0≤p l h) (hq : 0≤1-l-p l h)
    (hh : h∈Ioc (-(1:ℝ)/2) (1/2)) (hu : h*V l h∈Ioc (-(1:ℝ)/2) (1/2)) :
    feasible l h (witness l h) := by
  have h12 : 0≤l+(1-l-p l h) := add_nonneg hl hq
  constructor
  · constructor
    simp only [witness,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one,← ENNReal.ofReal_add hl hq,← ENNReal.ofReal_add h12 hp]
    rw [show l+(1-l-p l h)+p l h=1 by ring]; simp
  constructor
  · rw [witness,ae_add_measure_iff,ae_add_measure_iff]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) <;>
      simp only [ae_dirac_eq,Filter.eventually_pure] <;> first | exact hh | exact hu | constructor <;> norm_num
  · have df (w z : ℝ) : (ENNReal.ofReal w • Measure.dirac z) {h} ≠ ⊤ := by
      by_cases hz : z=h <;> simp [Measure.smul_apply, Measure.dirac_apply',measurableSet_singleton,hz]
    rw [measureReal_def,witness,Measure.add_apply,Measure.add_apply]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨df _ _,df _ _⟩) (df _ _),
      ENNReal.toReal_add (df _ _) (df _ _)]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_singleton _),smul_eq_mul,
      mul_one,ENNReal.toReal_ofReal hl]
    linarith only [@ENNReal.toReal_nonneg ((ENNReal.ofReal (1-l-p l h))*(Measure.dirac (h*V l h)) {h}),
      @ENNReal.toReal_nonneg ((ENNReal.ofReal (p l h))*(Measure.dirac (1/2:ℝ)) {h})]

theorem integrate {l h : ℝ} (hl : 0≤l) (hp : 0≤p l h) (hq : 0≤1-l-p l h) (f : ℝ→ℝ) :
    (∫ y,f y ∂witness l h)=l*f h+(1-l-p l h)*f (h*V l h)+p l h*f (1/2) := by
  have int (w z : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac (f:=f) (a:=z)).smul_measure (by simp)
  rw [witness,integral_add_measure ((int _ _).add_measure (int _ _)) (int _ _),
    integral_add_measure (int _ _) (int _ _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal hp]

def upper (l h e : ℝ) := safeCost e (X l h) (Y l h) (Z l h)

theorem upper_mem {l h e : ℝ} (hl : 0≤l) (hl' : l<1) (hp : 0≤p l h) (hq : 0≤1-l-p l h)
    (hh : h∈Ioc (-(1:ℝ)/2) (1/2)) (hu : h*V l h∈Ioc (-(1:ℝ)/2) (1/2))
    (hd : H (h*V l h)+1/4≠0) : h^4*upper l h e ∈ region l h e := by
  refine ⟨witness l h,witness_ok hl hp hq hh hu,?_⟩
  rw [integrate hl hp hq,integrate hl hp hq,integrate hl hp hq]
  have nn : 1-l ≠0 := (sub_pos.mpr hl').ne'
  have h₁ : l*h+(1-l-p l h)*(h*V l h)+p l h*(1/2)=h^2*X l h := by
    dsimp only [X,p,V,B]; field_simp; ring
  have h₂ : l*h^2+(1-l-p l h)*(h*V l h)^2+p l h*(1/2)^2=h^2*Y l h := by unfold Y p; ring
  have h₃ : l*h^3+(1-l-p l h)*(h*V l h)^3+p l h*(1/2)^3=h^2*Z l h := by unfold Z p; ring
  simp only at *
  rw [h₁,h₂,h₃,finite_plane _ _ _ _ (by rw [cancellation hd]; ring),safe_scale]
  unfold upper; ring

theorem upper_zero {l : ℝ} (hl : l<1) : upper l 0 0=16*(B l)^2 := by
  obtain ⟨_,hx,hy,hz⟩ := masses_zero hl
  unfold upper; rw [hx,hy,hz]; unfold safeCost a b va vb; ring

end
end SingularRecovery