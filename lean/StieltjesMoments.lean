import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.Arithmetic

open Polynomial Finset MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace StieltjesMoments

def den {m : ℕ} (p : Fin m → ℝ) := Lagrange.nodal univ p
def weight {m : ℕ} (p : Fin m → ℝ) := Lagrange.nodalWeight univ p
def constantPart {m : ℕ} (p : Fin m → ℝ) (f : ℝ[X]) := (f /ₘ den p).coeff 0

/-- A degree-m numerator has an affine expansion in the m measured simple poles. -/
theorem pole_expansion {m : ℕ} (p : Fin m → ℝ) (hp : Function.Injective p)
    (f : ℝ[X]) (hf : f.natDegree ≤ m) {x : ℝ} (hx : ∀ i, x ≠ p i) :
    f.eval x / (den p).eval x =
    constantPart p f + ∑ i, weight p i * (x - p i)⁻¹ * f.eval (p i) := by
  classical
  let D := den p
  have mon : D.Monic := Lagrange.nodal_monic
  have degD : D.natDegree = m := by simp [D,den,Lagrange.natDegree_nodal]
  have qdeg : (f /ₘ D).natDegree = 0 := by rw [natDegree_divByMonic _ mon,degD]; omega
  have split := modByMonic_add_div f mon
  have atpole (i : Fin m) : (f %ₘ D).eval (p i) = f.eval (p i) := by
    have h := congrArg (eval (p i)) split
    simpa [D,den, Lagrange.eval_nodal_at_node (Finset.mem_univ i)] using h
  have hdeg : (f %ₘ D).degree < ↑(univ : Finset (Fin m)).card := by
    simpa [D,den,Lagrange.degree_nodal] using degree_modByMonic_lt f mon
  have interp := Lagrange.eq_interpolate_of_eval_eq (s := univ) (fun i => f.eval (p i)) hp.injOn hdeg (fun i _ => atpole i)
  have interpval := congrArg (eval x) interp
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hx i)] at interpval
  have dn : D.eval x ≠ 0 := by
    simp only [D,den,Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hx i))
  have h := congrArg (eval x) split
  rw [eval_add,eval_mul,eq_C_of_natDegree_eq_zero qdeg,eval_C,interpval] at h
  apply (div_eq_iff dn).2
  rw [← h]
  dsimp [D,den,weight,constantPart]
  ring

def reading (p : ℝ) (μ : Measure ℝ) := ∫ x, (x-p)⁻¹ ∂μ

theorem reading_integrable {p : ℝ} (hp : p < 0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) : Integrable (fun x => (x-p)⁻¹) μ := by
  apply (integrable_const ((-p)⁻¹)).mono' (measurable_id.sub measurable_const).inv.aestronglyMeasurable
  filter_upwards [hs] with x hx
  have hpos : 0 < x-p := by linarith
  change ‖(x-p)⁻¹‖ ≤ (-p)⁻¹
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ (by linarith) (by linarith)

theorem tilted_moment {m : ℕ} (p : Fin m → ℝ) (hi : Function.Injective p)
    (hn : ∀ i, p i < 0) (f : ℝ[X]) (hf : f.natDegree ≤ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x) :
    (∫ x, f.eval x / (den p).eval x ∂μ) =
    constantPart p f + ∑ i, (weight p i * f.eval (p i)) * reading (p i) μ := by
  have term (i : Fin m) := (reading_integrable (hn i) μ hs).const_mul (weight p i * f.eval (p i))
  calc
    _ = ∫ x, constantPart p f + ∑ i, (weight p i * f.eval (p i)) * (x-p i)⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [pole_expansion p hi f hf (fun i => ne_of_gt (lt_of_lt_of_le (hn i) hx))]
      simp only [mul_right_comm]
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun i _ => term i)),
          integral_finset_sum _ (fun i _ => term i)]
      simp [integral_const_mul,reading]

/-- A positive-time raw response is a positively scaled simple-pole reading. -/
theorem raw_reading {t : ℝ} (ht : 0 < t) (μ : Measure ℝ) :
    (∫ x : ℝ, (1+t*x)⁻¹ ∂μ) = t⁻¹ * reading (-t⁻¹) μ := by
  rw [reading, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show 1+t*x = t*(x- -t⁻¹) by field_simp; ring]
  simp [mul_comm]

def corner {m : ℕ} (p : Fin m → ℝ) (Y err : Fin m → ℝ) (f : ℝ[X]) :=
  constantPart p f + ∑ i, f.eval (p i) * (weight p i * Y i + |weight p i| * err i)

/-- Continuous physical-axis atom bound for every polynomial square at every
feasible error width. Optimizing this inequality gives the Gram bound. -/
theorem atom_corner {m : ℕ} (p : Fin m → ℝ) (hi : Function.Injective p)
    (hn : ∀ i, p i < 0) (Q : ℝ[X]) (hq : (Q^2).natDegree ≤ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (Y err : Fin m → ℝ) (hb : ∀ i, |reading (p i) μ - Y i| ≤ err i) (z : ℝ) :
    μ.real {z} * (Q.eval z ^ 2 / (den p).eval z) ≤ corner p Y err (Q^2) := by
  let f := Q^2
  let pot := fun x : ℝ => f.eval x / (den p).eval x
  have eqn : pot =ᵐ[μ] fun x => constantPart p f +
      ∑ i, (weight p i * f.eval (p i)) * (x-p i)⁻¹ := by
    filter_upwards [hs] with x hx
    dsimp only [pot]
    rw [pole_expansion p hi f hq (fun i => ne_of_gt (lt_of_lt_of_le (hn i) hx))]
    simp only [mul_right_comm]
  have integ : Integrable pot μ := ((integrable_const _).add
    (integrable_finset_sum _ (fun i _ => (reading_integrable (hn i) μ hs).const_mul
      (weight p i * f.eval (p i))))).congr eqn.symm
  have h := integral_mono_ae ((integrable_const (pot z)).indicator (measurableSet_singleton z))
    integ (show ∀ᵐ x ∂μ, ({z} : Set ℝ).indicator (fun _ => pot z) x ≤ pot x from by
      filter_upwards [hs] with x hx
      by_cases h : x=z
      · simp [h]
      · rw [indicator_of_not_mem (by simpa using h : x ∉ ({z}:Set ℝ))]
        dsimp [pot,f]
        rw [eval_pow]
        apply div_nonneg (sq_nonneg _)
        simp only [den,Lagrange.eval_nodal]
        exact prod_nonneg fun i _ => sub_nonneg.mpr ((hn i).le.trans hx))
  rw [integral_indicator_const _ (measurableSet_singleton z)] at h
  change μ.real {z} * pot z ≤ ∫ x, f.eval x / (den p).eval x ∂μ at h
  rw [tilted_moment p hi hn f hq μ hs] at h
  apply le_trans (by simpa [pot,f] using h)
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  have hbound : weight p i * (reading (p i) μ - Y i) ≤ |weight p i| * err i :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))
  simp only [eval_pow]
  calc
    _ = Q.eval (p i)^2 * (weight p i * reading (p i) μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end StieltjesMoments