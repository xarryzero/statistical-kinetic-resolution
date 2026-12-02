import StieltjesDesign
open Polynomial Finset MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
namespace StieltjesEndpoint
open StieltjesMoments

/-- A compactified probability is represented by a finite physical measure
and the remaining mass at infinity, where every positive-time reading is zero. -/
theorem reading_integrable_finite {p : ℝ} (hp : p < 0) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) : Integrable (fun x => (x-p)⁻¹) μ := by
  apply (integrable_const ((-p)⁻¹)).mono' (measurable_id.sub measurable_const).inv.aestronglyMeasurable
  filter_upwards [hs] with x hx
  have hpos : 0 < x-p := by linarith
  change ‖(x-p)⁻¹‖ ≤ (-p)⁻¹
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ (by linarith) (by linarith)

theorem tilted_sub {m : ℕ} (p : Fin m → ℝ) (hi : Function.Injective p)
    (hn : ∀ i, p i < 0) (f : ℝ[X]) (hf : f.natDegree ≤ m)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x) :
    (∫ x, f.eval x / (den p).eval x ∂μ) =
    μ.real univ*constantPart p f + ∑ i, (weight p i * f.eval (p i)) * reading (p i) μ := by
  have term (i : Fin m) := (reading_integrable_finite (hn i) μ hs).const_mul (weight p i * f.eval (p i))
  calc
    _ = ∫ x, constantPart p f + ∑ i, (weight p i * f.eval (p i)) * (x-p i)⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [pole_expansion p hi f hf (fun i => ne_of_gt (lt_of_lt_of_le (hn i) hx))]
      simp only [mul_right_comm]
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun i _ => term i)),
          integral_finset_sum _ (fun i _ => term i)]
      simp [integral_const_mul,reading,smul_eq_mul]

theorem atom_with_infinity {m : ℕ} (p : Fin m → ℝ) (hi : Function.Injective p)
    (hn : ∀ i, p i < 0) (Q : ℝ[X]) (hq : (Q^2).natDegree ≤ m)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (Y err : Fin m → ℝ) (hb : ∀ i, |reading (p i) μ - Y i| ≤ err i) (z τ : ℝ) (sum1 : μ.real univ+τ=1) :
    μ.real {z} * (Q.eval z ^ 2 / (den p).eval z)+τ*constantPart p (Q^2) ≤ corner p Y err (Q^2) := by
  let f := Q^2
  let pot := fun x : ℝ => f.eval x / (den p).eval x
  have eqn : pot =ᵐ[μ] fun x => constantPart p f +
      ∑ i, (weight p i * f.eval (p i)) * (x-p i)⁻¹ := by
    filter_upwards [hs] with x hx
    dsimp only [pot]
    rw [pole_expansion p hi f hq (fun i => ne_of_gt (lt_of_lt_of_le (hn i) hx))]
    simp only [mul_right_comm]
  have integ : Integrable pot μ := ((integrable_const _).add
    (integrable_finset_sum _ (fun i _ => (reading_integrable_finite (hn i) μ hs).const_mul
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
  rw [tilted_sub p hi hn f hq μ hs] at h
  have hwide:=add_le_add_right h (τ*constantPart p (Q^2))
  change μ.real {z}*(f.eval z/(den p).eval z)+τ*constantPart p f≤_ at hwide
  change μ.real {z}*(Q.eval z^2/(den p).eval z)+τ*constantPart p f≤_
  rw [show Q.eval z^2=f.eval z by simp [f]]
  apply hwide.trans
  rw [show μ.real univ*constantPart p f + (∑i,weight p i*f.eval (p i)*reading (p i) μ)+τ*constantPart p f=constantPart p f+(∑i,weight p i*f.eval (p i)*reading (p i) μ) by linear_combination (constantPart p f)*sum1]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  have hbound : weight p i * (reading (p i) μ - Y i) ≤ |weight p i| * err i :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))
  simp only [f,eval_pow]
  calc
    _ = Q.eval (p i)^2 * (weight p i * reading (p i) μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)


theorem endpoint_value {r} (hr : 0<r) (p : Fin (2*r)→ℝ) (Q : ℝ[X]) (deg : Q.natDegree=r) :
    constantPart p (Q^2)=Q.leadingCoeff^2 ∧ 0<constantPart p (Q^2) := by
  have nz : Q≠0 := by intro h; simp [h] at deg; omega
  have Dm : (den p).Monic := Lagrange.nodal_monic
  have dd : (den p).natDegree=2*r := by simp [den,Lagrange.natDegree_nodal]
  have dq : (Q^2).natDegree=2*r := by rw [natDegree_pow,deg]
  have dv : (Q^2 /ₘ den p).natDegree=0 := by rw [natDegree_divByMonic _ Dm,dq,dd,Nat.sub_self]
  have lead : (den p).degree≤(Q^2).degree := by
    rw [degree_eq_natDegree Dm.ne_zero,degree_eq_natDegree (pow_ne_zero 2 nz),dd,dq]
  have e:=leadingCoeff_divByMonic_of_monic Dm lead
  rw [←coeff_natDegree,dv,leadingCoeff_pow] at e
  have e1 : constantPart p (Q^2)=Q.leadingCoeff^2 := e
  exact ⟨e1,e1.symm ▸ sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr nz)⟩

end StieltjesEndpoint