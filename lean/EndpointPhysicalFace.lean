import EndpointRayMinimum
open scoped BigOperators InnerProductSpace Topology
open Set EndpointCone EndpointPhysical EndpointRaw EndpointWitness EndpointAnchored EndpointSubgrid
noncomputable section
namespace EndpointPhysicalFace
variable {I : Type*} [Fintype I]
def lifted (m : ℕ) (t b : I → ℝ) (u : ℝ) := ∑ i,b i*column m (t i) u
def observed (t b : I → ℝ) (u : ℝ) := ∑ i,b i*response (t i) u

theorem lift_eq {m : ℕ} (t b : I → ℝ)
    (hj : ∀ j : Fin m, ∑ i,b i*a (t i) (j.val+1)=0)
    {u : ℝ} (hu : 0≤u) (hne : u≠1) : lifted m t b u=scale m u*observed t b u := by
  unfold lifted observed
  simp_rw [affine_column m _ hu,rawValue,if_neg hne,mul_add,Finset.sum_add_distrib]
  have hsub : ∑ i, b i*∑ j : Fin m,a (t i) (j.val+1)*shift m u j=0 := by
    simp_rw [Finset.mul_sum,←mul_assoc]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero
    intro j _; rw [← Finset.sum_mul,hj j,zero_mul]
  rw [hsub,add_zero]; simp [Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem physical_face {m : ℕ} (hm : Even (m+1)) {t : Fin ((m+1)+1) → ℝ}
    (ht : StrictMono t) (hp : ∀ i,0<t i) (b : Fin ((m+1)+1) → ℝ)
    (hj : ∀ j : Fin m, ∑ i,b i*a (t i) (j.val+1)=0)
    (htop : 0<lifted m t b 1)
    {T : ℝ} (hT : 1<T) (hnn : ∀ u∈Icc 0 T,0≤lifted m t b u) :
    (∀ u∈Icc 0 T,lifted m t b u=0 → u=0) ∨ (∀ u∈Icc 0 T,lifted m t b u=0 → u=T) := by
  let tt : Fin (((m+1)+1)+1) → ℝ := Fin.cons 0 t
  let ww : Fin (((m+1)+1)+1) → ℝ := Fin.cons (-(∑ i,b i)) b
  let E := Real.log T
  have hE : 0<E := Real.log_pos hT
  have hpT := zero_lt_one.trans hT
  have rt (x : ℝ) : EndpointFace.score tt ww x = observed t b (Real.exp x) := by
    rw [EndpointFace.score,Fin.sum_univ_succ]
    simp only [observed,response,ww,tt,Fin.cons_zero,Fin.cons_succ,zero_mul,Real.exp_zero,mul_one,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_sub,Finset.sum_sub_distrib]
    simp [sub_eq_add_neg,mul_comm,add_comm]
  have rt0 : ww 0 = observed t b 0 := by simp [ww,observed,response,Real.zero_rpow (hp _).ne']
  have hnc : ∃i,ww i ≠0 := by
    by_contra hneg
    have bw (i : Fin ((m+1)+1)) : b i=0 := by
      by_contra hi; exact hneg ⟨i.succ,hi⟩
    simp [lifted,bw] at htop
  have hscore : ∀ x≤E,0≤EndpointFace.score tt ww x := by
    intro x hx; rw [rt]
    by_cases h : x=0
    · subst x; simp [observed,response]
    have ru : Real.exp x≠1 := by simpa using h
    have rx : Real.exp x ≤ T := (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log hpT)
    have hh := hnn (Real.exp x) ⟨(Real.exp_pos x).le,rx⟩
    rw [lift_eq t b hj (Real.exp_pos _).le ru] at hh
    exact nonneg_of_mul_nonneg_right hh (scale_pos hm (Real.exp_pos _).le)
  have jet (j : ℕ) (jl : j<m+1) : ∑ i,ww i*(tt i)^j*Real.exp (tt i*0)=0 := by
    cases j with
    | zero => rw [Fin.sum_univ_succ]; simp [ww,tt]
    | succ j =>
      have hh := congrArg (fun v : ℝ => ((j+1).factorial:ℝ)*v) (hj ⟨j,by omega⟩)
      have fact : ((j+1).factorial:ℝ)≠0 := by positivity
      rw [Fin.sum_univ_succ]; simp [ww,tt]
      simpa [a,Finset.mul_sum,fact,mul_comm,mul_left_comm,mul_assoc] using hh
  obtain ⟨inter,extr⟩ := EndpointFace.one_surplus (augmented_times ht hp) ww hnc hE hscore jet
  have interior (u : ℝ) (hu : 0<u) (hbig : u<T) : 0<lifted m t b u := by
    by_cases hi : u=1
    · simpa [hi] using htop
    have hl : Real.log u≠0 := fun e => hi (Real.log_injOn_pos hu (by norm_num : (1:ℝ)∈Ioi 0) (e.trans Real.log_one.symm))
    have H := inter (Real.log u) (Real.log_lt_log hu hbig) hl
    rw [rt,Real.exp_log hu] at H
    rw [lift_eq _ _ hj hu.le hi]
    exact mul_pos (scale_pos hm hu.le) H
  have boundary (u : ℝ) (hu : u∈Icc 0 T) (hz : lifted m t b u=0) : u=0 ∨ u=T := by
    by_cases h0 : u=0; exact Or.inl h0
    by_cases he : u=T; exact Or.inr he
    exact False.elim ((interior _ (lt_of_le_of_ne hu.1 (Ne.symm h0)) (lt_of_le_of_ne hu.2 he)).ne' hz)
  rcases extr with e|e
  · left; intro u hu hz
    rcases boundary u hu hz with h|h; exact h
    subst u
    have hx := lift_eq t b hj hpT.le hT.ne'
    rw [hz,eq_comm] at hx
    rw [rt,Real.exp_log hpT] at e
    exact False.elim (e ((mul_eq_zero.mp hx).resolve_left (scale_pos hm hpT.le).ne'))
  · right; intro u hu hz
    rcases boundary u hu hz with h|h; swap; exact h
    subst u; rw [rt0] at e
    have hh := lift_eq t b hj (u:=0) le_rfl (by norm_num)
    exact False.elim (e (by simpa [scale,hz] using hh.symm))
end EndpointPhysicalFace