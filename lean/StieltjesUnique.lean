import StieltjesGram
import Mathlib.Algebra.Polynomial.Roots
open Polynomial Finset MeasureTheory Set Matrix
noncomputable section
namespace StieltjesUnique
open StieltjesMoments

theorem finite_identification {m : ℕ} (p : Fin m→ℝ) (hi : Function.Injective p)
    (hn : ∀ i, p i<0) (T : Finset ℝ) (size : T.card≤m+1)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ x ∂μ, x∈T ∧ 0≤x) (hv : ∀ᵐ x ∂ν, x∈T ∧ 0≤x)
    (obs : ∀ i, reading (p i) μ=reading (p i) ν) : μ=ν := by
  classical
  ext A hA
  let v := A.indicator (fun x => (den p).eval x)
  let f := Lagrange.interpolate T id v
  have deg : f.natDegree ≤ m := (natDegree_le_of_degree_le
    (Lagrange.degree_interpolate_le v Function.injective_id.injOn)).trans (by omega)
  have test (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x∈T ∧ 0≤x) :
      (∫ x, f.eval x/(den p).eval x ∂ρ) = ρ.real A := by
    have heq : (fun x => f.eval x/(den p).eval x) =ᵐ[ρ] A.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [hρ] with x hx
      have hy : f.eval x = v x := Lagrange.eval_interpolate_at_node v Function.injective_id.injOn hx.1
      have hden : 0<(den p).eval x := by
        simp only [den,Lagrange.eval_nodal]; apply prod_pos; intro i _; exact sub_pos.mpr ((hn i).trans_le hx.2)
      rw [hy]; by_cases h : x∈A <;> simp [v,h,hden.ne']
    rw [integral_congr_ae heq,integral_indicator_const _ hA]; simp
  apply (measureReal_eq_measureReal_iff).mp
  rw [←test μ hm,←test ν hv,tilted_moment p hi hn f deg μ (hm.mono (fun _ h=>h.2)),
    tilted_moment p hi hn f deg ν (hv.mono (fun _ h=>h.2))]
  simp_rw [obs]

/-- Two nonnegative slacks vanish separately at the optimum. This determines
the full physical support and the signed value of every simple-pole reading. -/
theorem saturate {m : ℕ} (p Y err : Fin m→ℝ) (hi : Function.Injective p)
    (hn : ∀ i,p i<0) (Q : ℝ[X]) (deg : (Q^2).natDegree≤m)
    (nonpole : ∀ i, Q.eval (p i)≠0) (z : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ,0≤x)
    (box : ∀ i, |reading (p i) μ - Y i|≤err i)
    (sharp : μ.real {z}*(Q.eval z^2/(den p).eval z)=corner p Y err (Q^2)) :
    (∀ᵐ x ∂μ, x=z ∨ Q.eval x=0) ∧
      ∀ i, weight p i*(reading (p i) μ-Y i)=|weight p i| * err i := by
  classical
  let f := Q^2
  let U := fun x : ℝ => Q.eval x^2/(den p).eval x
  let L := ({z}:Set ℝ).indicator (fun _ => U z)
  have rep : U =ᵐ[μ] fun x => constantPart p f +
      ∑ i, (weight p i*f.eval (p i))*(x-p i)⁻¹ := by
    filter_upwards [hs] with x hx
    change Q.eval x^2/(den p).eval x = _
    rw [←eval_pow,pole_expansion p hi _ deg (fun i=>(lt_of_lt_of_le (hn i) hx).ne')]
    simp [f,mul_right_comm]
  have iu : Integrable U μ := ((integrable_const _).add (integrable_finset_sum _ (fun i _ =>
    (reading_integrable (hn i) μ hs).const_mul (weight p i*f.eval (p i))))).congr rep.symm
  have il : Integrable L μ := (integrable_const _).indicator (measurableSet_singleton _)
  have posden {x} (hx : 0≤x) : 0 < (den p).eval x := by
    simp only [den,Lagrange.eval_nodal]; exact prod_pos fun i _=>sub_pos.mpr ((hn i).trans_le hx)
  have lu : L ≤ᵐ[μ] U := by
    filter_upwards [hs] with x hx
    by_cases h : x=z
    · simp [L,h]
    · simpa [L,h,U] using div_nonneg (sq_nonneg (Q.eval x)) (posden hx).le
  have eqL : (∫ x, L x ∂μ) = μ.real {z}*U z := integral_indicator_const _ (measurableSet_singleton _)
  have eqU : (∫ x, U x ∂μ) = constantPart p f + ∑ i, (weight p i*f.eval (p i))*reading (p i) μ := by
    simpa [f,U] using tilted_moment p hi hn f deg μ hs
  let slack := fun i => |weight p i| * err i - weight p i*(reading (p i) μ-Y i)
  have sl (i) : 0 ≤ slack i := by
    have h : weight p i*(reading (p i) μ-Y i) ≤ |weight p i| * err i := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (box i) (abs_nonneg _))
    exact sub_nonneg.mpr h
  have diff : corner p Y err f-(∫ x, U x ∂μ) = ∑ i, Q.eval (p i)^2*slack i := by
    rw [eqU]; unfold corner; rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro i _; simp only [slack,f,eval_pow]; ring
  have nonn := sum_nonneg (fun (i : Fin m) (_ : i ∈ Finset.univ) => mul_nonneg (sq_nonneg (Q.eval (p i))) (sl i))
  have mono := integral_mono_ae il iu lu
  have eq' : (∫ x,L x ∂μ)=corner p Y err f := eqL.trans sharp
  have eqint : (∫ x, U x ∂μ)=(∫ x,L x ∂μ) := by linarith only [mono,diff,nonn,eq']
  have zero : (fun x=>U x-L x)=ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (lu.mono (fun _ h=>sub_nonneg.mpr h)) (iu.sub il)).mp (by rw [integral_sub iu il,eqint,sub_self])
  refine ⟨?_,?_⟩
  · filter_upwards [zero,hs] with x h hx
    by_cases a : x=z
    · exact Or.inl a
    · right
      change U x-L x=0 at h
      simp [L,a,U,(posden hx).ne'] at h
      exact h
  · have sum0 : ∑ i,Q.eval (p i)^2*slack i=0 := by linarith only [diff,eqint,eq']
    have all := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈Finset.univ)=>mul_nonneg (sq_nonneg (Q.eval (p i))) (sl i))).mp sum0
    intro i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (all i (mem_univ _))).resolve_left (pow_ne_zero _ (nonpole i)))).symm
theorem unique_certificate {r : ℕ} (p Y err : Fin (2*r)→ℝ) (hi : Function.Injective p)
    (hn : ∀ j,p j<0) (Q : ℝ[X]) (hQ : Q ≠ 0) (hd : Q.natDegree ≤ r)
    (np : ∀ j, Q.eval (p j) ≠ 0) (z : ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂μ, 0≤x) (ht : ∀ᵐ x ∂ν, 0≤x)
    (bm : ∀ j, |reading (p j) μ-Y j|≤err j) (bv : ∀ j, |reading (p j) ν-Y j|≤err j)
    (eqn : μ.real {z}*(Q.eval z^2/(den p).eval z)=corner p Y err (Q^2))
    (same : ν.real {z}=μ.real {z}) : μ=ν := by
  classical
  have deg := natDegree_pow_le_of_le 2 hd
  obtain ⟨sm,cm⟩ := saturate p Y err hi hn Q deg np z μ hs bm eqn
  obtain ⟨sv,cv⟩ := saturate p Y err hi hn Q deg np z ν ht bv (by rwa [same])
  let T := insert z Q.roots.toFinset
  have bnd : T.card≤2*r+1 := by
    have a := card_insert_le z Q.roots.toFinset
    have b := Multiset.toFinset_card_le Q.roots
    have c := card_roots' Q
    dsimp [T]; omega
  have nodes (x : ℝ) (h : x=z ∨ Q.eval x=0) : x∈T := by
    rcases h with h|h
    · simp [T,h]
    · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h))
  apply finite_identification p hi hn T bnd μ ν
  · filter_upwards [sm,hs] with x hx ht; exact ⟨nodes _ hx,ht⟩
  · filter_upwards [sv,ht] with x hx ht; exact ⟨nodes _ hx,ht⟩
  · intro i
    have nz : weight p i ≠ 0 := by
      unfold weight Lagrange.nodalWeight
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact inv_ne_zero (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hi h).symm))
    have h := mul_left_cancel₀ nz ((cm i).trans (cv i).symm)
    linarith

private theorem corner_nodes_compat {r m : ℕ} (p Y err : Fin m→ℝ) (hi : Function.Injective p)
    (hn : ∀ i,p i<0) (c : Fin (r+1)→ℝ) (hd : ((StieltjesGram.poly c)^2).natDegree≤m) :
    corner p Y err ((StieltjesGram.poly c)^2) =
    ((den p).eval 0)⁻¹*(c ⬝ᵥ StieltjesGram.vec r 0)^2 +
      ∑ j,StieltjesGram.coeff p Y err j*(c ⬝ᵥ StieltjesGram.vec r (p j))^2 := by
  rw [StieltjesGram.corner_nodes hi hn _ _ _ hd]
  simp only [eval_pow,StieltjesGram.eval_poly]
  ring
theorem inverse_unique {r : ℕ} (p Y err : Fin (2*r)→ℝ)
    (hi : Function.Injective p) (hn : ∀ j,p j<0) (z : ℝ) (hz : 0≤z)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂μ, 0≤x) (ht : ∀ᵐ x ∂ν, 0≤x)
    (bm : ∀ j, |reading (p j) μ-Y j|≤err j) (bv : ∀ j, |reading (p j) ν-Y j|≤err j)
    (hg : IsUnit (StieltjesGram.gram r p Y err).det) :
    let G := StieltjesGram.gram r p Y err
    let v := StieltjesGram.vec r z
    let c := G⁻¹ *ᵥ v
    let k := v ⬝ᵥ c
    (∀ i, (StieltjesGram.poly c).eval (p i)≠0) → 0<k →
    μ.real {z}=(den p).eval z/k → ν.real {z}=μ.real {z} → μ=ν := by
  intro G v c k np hk mass same
  let Q := StieltjesGram.poly c
  have dg := StieltjesGram.deg_poly c
  have D := natDegree_pow_le_of_le 2 dg
  have gz : G *ᵥ c=v := by
    dsimp [c]; rw [Matrix.mulVec_mulVec,G.mul_nonsing_inv hg,Matrix.one_mulVec]
  have qz : Q.eval z=k := (StieltjesGram.eval_poly c z).trans (dotProduct_comm _ _)
  have qn : Q ≠ 0 := by intro he; rw [he,eval_zero] at qz; linarith
  have energy := StieltjesGram.quadratic p Y err c
  change c ⬝ᵥ (G *ᵥ c) = _ at energy
  rw [gz,dotProduct_comm c v] at energy
  have dp : 0 < (den p).eval z := by
    simp only [den,Lagrange.eval_nodal]; exact prod_pos fun i _=>sub_pos.mpr ((hn i).trans_le hz)
  apply unique_certificate p Y err hi hn Q qn dg np z μ ν hs ht bm bv _ same
  rw [qz,mass,corner_nodes_compat p Y err hi hn c D]
  calc
    _ = k := by field_simp [hk.ne',dp.ne']; ring
    _ = _ := energy
end StieltjesUnique
