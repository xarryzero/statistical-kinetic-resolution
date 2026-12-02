import EndpointSubgrid
open scoped BigOperators Topology
open Set Filter EndpointOrientation EndpointAnchored EndpointCompact EndpointSubgrid
noncomputable section
namespace EndpointWitness

def response (t u : ℝ) := u^t-1
def column (m : ℕ) (t u : ℝ) := entry t (m+1) u-entry 0 (m+1) u

theorem zero_frequency (m : ℕ) (x : ℝ) : lift 0 (m+1) x=0 := by
  have hs : poly 0 ((m+1)+1) x=1 := by
    unfold poly
    rw [Finset.sum_eq_single 0]
    · simp [a]
    · intro b _ hb; simp [a,zero_pow hb]
    · simp
  simp [lift,hs,a]

theorem centre_column (m : ℕ) (t : ℝ) : column m t 1=a t (m+1) := by
  simp [column,at_centre,a]

theorem positive_response {I : Type*} [Fintype I] {m : ℕ} (hm : Even (m+1))
    (t b : I → ℝ) (hl : ∀ j : Fin m, ∑ k, b k*a (t k) (j.val+1)=0)
    {u : ℝ} (hu : 0≤u) (hne : u≠1) (he : 0<∑ k, b k*column m (t k) u) :
    0<∑ k,b k*response (t k) u := by
  by_cases h0 : u=0
  · subst u
    simpa [column,response,entry,cut_vanish (show (0:ℝ)≤1/2 by norm_num)] using he
  have hpos := lt_of_le_of_ne hu (Ne.symm h0)
  have hx : Real.log u≠0 := fun e => hne (Real.log_injOn_pos hpos (by norm_num : (1:ℝ)∈Ioi 0) (e.trans Real.log_one.symm))
  let x := Real.log u
  have re (k : I) : response (t k) u = poly (t k) (m+1) x-1 + x^(m+1)*lift (t k) (m+1) x := by
    unfold response; rw [Real.rpow_def_of_pos hpos]; change Real.exp (x*t k)-1=_
    rw [mul_comm x,exact_lift (m+1) hx]; ring
  have polyzero : ∑ k, b k*(poly (t k) (m+1) x-1)=0 := by
    have poly' (k : I) : poly (t k) (m+1) x-1=∑ j ∈ Finset.range m,a (t k) (j+1)*x^(j+1) := by
      unfold poly; rw [Finset.sum_range_succ']; simp [a]
    simp_rw [poly',Finset.mul_sum,←mul_assoc]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero
    intro j hj; rw [← Finset.sum_mul,hl ⟨j,Finset.mem_range.mp hj⟩,zero_mul]
  have g : ∑ k,b k*response (t k) u=x^(m+1)*∑ k,b k*lift (t k) (m+1) x := by
    simp_rw [re,mul_add,Finset.sum_add_distrib]; rw [polyzero,zero_add]
    simp [Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  have ec (k : I) : column m (t k) u = cut u*lift (t k) (m+1) x+(1-cut u)*response (t k) u := by
    simp [column,entry,zero_frequency,response,x]; ring
  have et : ∑ k,b k*column m (t k) u =
      (cut u + (1-cut u)*x^(m+1)) * ∑ k,b k*lift (t k) (m+1) x := by
    rw [add_mul,mul_assoc,←g]
    simp [ec,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  have epos : 0<cut u+(1-cut u)*x^(m+1) := by
    by_cases hc : cut u=0
    · simpa [hc] using hm.pow_pos hx
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (cut_nonneg _) (Ne.symm hc))
        (mul_nonneg (sub_nonneg.mpr (cut_le _)) (hm.pow_pos hx).le)
  rw [et] at he
  rw [g]; exact mul_pos (hm.pow_pos hx) (pos_of_mul_pos_right he epos.le)

theorem escape_basis {m : ℕ} (hm : Even (m+1)) {t : Fin m ⊕ Fin 1 → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) :
    ∃ b : Fin m ⊕ Fin 1 → ℝ,
      (∀ j : Fin m, ∑ k,b k*a (t k) (j.val+1)=0) ∧
      (∑ k,b k*a (t k) (m+1))=1 ∧
      (∀ u : ℝ, 0≤u → 0<∑ k,b k*column m (t k) u) ∧
      (∀ u : ℝ, 0≤u → u≠1 → 0<∑ k,b k*response (t k) u) := by
  let B := EndpointSubgrid.raw m t (fun _ => 1) (fun _ : Fin 1 => 1)
  have hB : B.det≠0 := by
    simpa [EndpointBinet.minorRows,B] using minor_ne hm ht hp (hw:=fun _ => zero_lt_one) (x:=fun _ : Fin 1 => (1:ℝ))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => zero_le_one) id Function.injective_id
  have sur : Function.Surjective B.transpose.mulVec := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr; rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hB
  let val (j : Fin m⊕Fin 1) : ℝ := Sum.elim (fun _ => 0) (fun _ => 1) j
  obtain ⟨b,hb⟩ := sur val
  have hl (j : Fin m) : ∑ k,b k*a (t k) (j.val+1)=0 := by
    simpa [B,val,Matrix.mulVec,dotProduct,raw,col,mul_comm] using congrFun hb (Sum.inl j)
  have hh : (∑ k,b k*column m (t k) 1)=1 := by
    simpa [B,val,Matrix.mulVec,dotProduct,raw,col,column,mul_comm] using congrFun hb (Sum.inr 0)
  have htop : (∑ k,b k*a (t k) (m+1))=1 := by simpa [centre_column] using hh
  let g (u : ℝ) := ∑ k,b k*column m (t k) u
  have hc : Continuous g := by
    apply continuous_finset_sum; intro k _
    exact continuous_const.mul ((continuous_entry (hp _).le _).sub (continuous_entry le_rfl _))
  have hn (u : ℝ) (h : 0≤u) : g u≠0 := by
    intro hzero
    have z := physical_null hm (I:=Fin m⊕Fin 1) (p:=1) (by simp) ht hp
      (x:=fun _ : Fin 1 => u) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => h) b (by
        rintro (j|j)
        · simpa [col,mul_comm] using hl j
        · simpa [col,g,column,mul_comm] using hzero)
    simp [z] at htop
  have hpos (u : ℝ) (hu : 0≤u) : 0<g u := by
    let f (s : ℝ) := g ((1-s)+s*u)
    have hcon : Continuous f := hc.comp (by fun_prop)
    have H := sign_on_chord f hcon.continuousOn (fun s hs => hn _ (add_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg hs.1 hu)))
    simpa [f,show g 1=1 from hh] using H
  exact ⟨b,hl,htop,hpos,fun u hu hnu => positive_response hm t b hl hu hnu (hpos u hu)⟩

end EndpointWitness
namespace EndpointWitness
/-- Minimal physical subgrid, indexed by consecutive finite slots as in the manuscript. -/
theorem escape_finite {m : ℕ} (hm : Even (m+1)) {t : Fin (m+1) → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) :
    ∃ b : Fin (m+1) → ℝ,
      (∀ j : Fin m, ∑ k,b k*a (t k) (j.val+1)=0) ∧
      (∑ k,b k*a (t k) (m+1))=1 ∧
      (∀ u : ℝ, 0≤u → 0<∑ k,b k*column m (t k) u) ∧
      (∀ u : ℝ, 0≤u → u≠1 → 0<∑ k,b k*response (t k) u) := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m+1) := finSumFinEquiv
  obtain ⟨a',h1,h2,h3,h4⟩ := escape_basis hm (ht.comp e.injective) (fun i => hp (e i))
  refine ⟨a' ∘ e.symm,?_,?_,?_,?_⟩
  · intro j; rw [← e.sum_comp]; simpa [Function.comp_def] using h1 j
  · rw [← e.sum_comp]; simpa [Function.comp_def] using h2
  · intro u hu; rw [← e.sum_comp]; simpa [Function.comp_def] using h3 u hu
  · intro u hu hn; rw [← e.sum_comp]; simpa [Function.comp_def] using h4 u hu hn

theorem rate_limit {I : Type*} [Fintype I] (b t : I → ℝ) (hp : ∀ i,0<t i) (c : ℝ) :
    Tendsto (fun k : ℝ => ∑ i,b i*(Real.exp (t i*(c-k))-1))
      atTop (𝓝 (∑ i,b i*response (t i) 0)) := by
  apply tendsto_finset_sum; intro i _
  have hb : Tendsto (fun k : ℝ => c-k) atTop atBot := by
    apply tendsto_atBot.mpr; intro y; filter_upwards [eventually_ge_atTop (c-y)] with k hk; linarith
  have h := Real.tendsto_exp_atBot.comp (hb.const_mul_atBot (hp i))
  simpa [Function.comp_def,response,Real.zero_rpow (hp i).ne'] using
    (tendsto_const_nhds (x:=b i)).mul (h.sub (tendsto_const_nhds (x:=(1:ℝ))))

theorem compact_floor {I : Type*} [Fintype I] (m : ℕ) (b t : I → ℝ)
    (hp : ∀ i,0<t i) (h : ∀ u : ℝ, 0≤u → 0<∑ i,b i*column m (t i) u)
    {U : ℝ} (hU : 0≤U) :
    ∃ δ : ℝ, 0<δ ∧ ∀ u∈Icc 0 U, δ≤∑ i,b i*column m (t i) u := by
  have hc : Continuous (fun u => ∑ i,b i*column m (t i) u) := by
    apply continuous_finset_sum; intro k _
    exact continuous_const.mul ((continuous_entry (hp _).le _).sub (continuous_entry le_rfl _))
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hc.continuousOn
  exact ⟨_,h _ hu.1,hmin⟩
end EndpointWitness

