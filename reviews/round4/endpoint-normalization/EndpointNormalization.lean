import StieltjesAxis
import KernelMeasurement
open scoped BigOperators
open Finset Polynomial
namespace ReviewEndpoint
open StieltjesDesign StieltjesMoments

/-- The time-normalized denominator in the paper versus the monic denominator in Lean. -/
theorem time_den {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (z : ℝ) :
    (∏ i, (1 + t i*z)) = (∏ i, t i) * (den (poles t)).eval z := by
  unfold den Lagrange.nodal
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change 1 + t i * z = t i * (z - -(t i)⁻¹)
  rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ (ht i).ne']
  ring

noncomputable def paperDen {m : ℕ} (t : Fin m → ℝ) : ℝ[X] :=
    ∏ i, (1 + C (t i)*X)

theorem polynomial_den {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0<t i) :
    paperDen t = C (∏ i, t i) * den (poles t) := by
  apply Polynomial.funext
  intro z
  simpa [paperDen, Polynomial.eval_prod] using time_den t ht z

theorem denominator_leading {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0<t i) :
    (paperDen t).leadingCoeff = ∏ i, t i := by
  have mon : (den (poles t)).Monic := Lagrange.nodal_monic
  rw [polynomial_den t ht, leadingCoeff_mul, leadingCoeff_C, mon, mul_one]

open MeasureTheory in
theorem translated_reference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (f : ℝ→E) (k : ℝ) (x w : Fin r → ℝ) (μ : Measure ℝ) :
    KernelMeasurement.lawGap (fun u=>f (k+u)) x w μ =
        (∫u,f (k+u) ∂μ)-∑i,w i • f (k+x i) := rfl

/-- Rescaling the polynomial Q cancels, whereas rescaling the denominator
contributes its leading coefficient once. -/
theorem penalty {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (z l q : ℝ) :
    (∏ i, (1+t i*z))*l^2/((∏ i, t i)*q^2) =
        (den (poles t)).eval z*l^2/q^2 := by
  rw [time_den t ht]
  have pos : 0 < ∏ i, t i := Finset.prod_pos (fun i _ => ht i)
  by_cases hq : q=0
  · simp [hq]
  · field_simp [pos.ne', hq]
    ring

/-- Explicit counterexample to omitting the leading coefficient.
    a is the query mass; b is the finite companion mass; w is the mass at infinity. -/
theorem example_comparison :
    let a : ℚ := 227/447
    let b : ℚ := 15251/31290
    let w : ℚ := 1/210
    let y : ℚ := 51/100
    0<a ∧ 0<b ∧ 0<w ∧ a+b+w=1 ∧
    a/3+b/(1+y)=31/63 ∧ a/5+b/(1+2*y)=12/35 ∧
    (11/21 : ℚ)/3+(1-11/21)/(1+(1/2 : ℚ))=31/63 ∧
    (11/21 : ℚ)/5+(1-11/21)/(1+2*(1/2 : ℚ))=12/35 ∧
    (10/3 : ℚ)-15*(31/63)+(40/3)*(12/35)=11/21 ∧
    11/21-a-w*(10/3)=1/9387 ∧ 11/21-a-w*(20/3)= -148/9387 := by
  norm_num

theorem majorant {x : ℝ} (hx : 0≤x) :
    10/3-15/(1+x)+(40/3)/(1+2*x) = (20/3)*(x-1/2)^2/((1+x)*(1+2*x)) := by
  have h1 : 1+x≠0 := by positivity
  have h2 : 1+2*x≠0 := by positivity
  field_simp
  ring

#print axioms time_den
#print axioms polynomial_den
#print axioms denominator_leading
#print axioms translated_reference
#print axioms penalty
#print axioms example_comparison
#print axioms majorant
end ReviewEndpoint
