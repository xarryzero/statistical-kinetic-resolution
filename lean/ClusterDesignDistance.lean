import ClusterPlan

/-! Equality of the static design objective with the distance to the physical
closed cone and the uniform sharp law for all finite Laplace designs. -/
open Finset Set Filter Metric ClusterCardinal ClusterObservedNorm ClusterStaticDesign ClusterPlan
open scoped BigOperators Topology
noncomputable section
namespace ClusterDesignDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def generators {n : ℕ} (M : ℕ) (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) : Set E :=
  ((nspace (M-1) t W : Submodule ℝ E) : Set E) ∪
    ((fun y=>W (ClusterSlice.response t (Real.exp (-y)))) '' Set.Ici l)

def gamma {n : ℕ} (M : ℕ) (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) :=
  infDist (-(W (ClusterSlice.jet t M))) (MeasuredCone.closedCone (generators M t W l))

omit [FiniteDimensional ℝ E] in
theorem cone_add {S : Set E} {x y : E} (hx : x∈MeasuredCone.closedCone S)
    (hy : y∈MeasuredCone.closedCone S) : x+y∈MeasuredCone.closedCone S := by
  have aux (p : E) (hp : MeasuredCone.SumCone S p) : p+y∈MeasuredCone.closedCone S :=
    map_mem_closure (continuous_const.add continuous_id) hy (fun q hq => MeasuredCone.SumCone.add hp hq)
  exact (show closure {p | MeasuredCone.SumCone S p} ⊆ {p | p+y∈MeasuredCone.closedCone S} from
    closure_minimal (fun p hp=>aux p hp) (isClosed_closure.preimage (continuous_id.add continuous_const))) hx

omit [FiniteDimensional ℝ E] in
theorem cone_scale {S : Set E} {x : E} (hx : x∈MeasuredCone.closedCone S)
    {p : ℝ} (hp : 0≤p) : p • x∈MeasuredCone.closedCone S :=
  map_mem_closure (continuous_id'.const_smul p) hx (fun _ hy=>MeasuredCone.SumCone.scale p hp hy)

omit [FiniteDimensional ℝ E] in
theorem cone_sum {S : Set E} {ι : Type*} (q : Finset ι) (v : ι→E)
    (h : ∀i∈q,v i∈MeasuredCone.closedCone S) : ∑i∈q,v i∈MeasuredCone.closedCone S := by
  classical
  induction q using Finset.induction_on with
  | empty => simp only [sum_empty]; exact subset_closure MeasuredCone.SumCone.zero
  | @insert i q hi ih =>
    rw [sum_insert hi]
    exact cone_add (h _ (mem_insert_self ..)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))

omit [FiniteDimensional ℝ E] in
theorem gamma_eq {M n : ℕ} (_Mpos : 0<M) (t : Fin n→ℝ) (hp : ∀i,0<t i)
    (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) (p : Plan M t W l) :
    gamma M t W l=p.support (ClusterSlice.jet t M) := by
  classical
  let S := generators M t W l
  let T := MeasuredCone.closedCone S
  let V := W (ClusterSlice.jet t M)
  let b := p.support.comp W.symm.toContinuousLinearMap
  have bW (v : Fin n→ℝ) : b (W v)=p.support v := by simp [b]
  have bu (x : E) : b x≤‖x‖ := by simpa [b] using p.dualBound (W.symm x)
  have bn (x : E) (hx : x∈nspace (M-1) t W) : b x=0 := by
    have zz : nspace (M-1) t W ≤ LinearMap.ker (b : E→ₗ[ℝ] ℝ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change b (W (ClusterSlice.jet t (i.val+1)))=0
      rw [bW]; exact p.lowSupport _ (by omega) (by have := i.isLt; omega)
    exact zz hx
  have pos (x : E) (hx : x∈T) : 0≤b x := by
    apply MeasuredCone.cone_positive b _ x hx
    rintro v (hv|⟨y,hy,rfl⟩)
    · exact (bn v hv).ge
    · rw [bW]
      exact p.posSupport _ ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg hy)⟩
  have mem (u : ℝ) (hu : u∈Set.Icc 0 (Real.exp (-l))) : W (ClusterSlice.response t u)∈T := by
    by_cases zero : u=0
    · subst u
      have lim : Tendsto (fun y:ℝ=>W (ClusterSlice.response t (Real.exp (-y)))) atTop (𝓝 (W (ClusterSlice.response t 0))) := by
        have cc : Continuous (fun u=>W (ClusterSlice.response t u)) := W.continuous.comp
          ((continuous_pi (fun i=>(Real.continuous_rpow_const (hp i).le))).sub continuous_const)
        exact cc.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
      apply mem_closure_of_tendsto lim
      filter_upwards [eventually_ge_atTop l] with y hy
      exact MeasuredCone.SumCone.gen (Or.inr ⟨y,hy,rfl⟩)
    · have up : 0<u := lt_of_le_of_ne hu.1 (Ne.symm zero)
      have logh := Real.log_le_log up hu.2
      rw [Real.log_exp] at logh
      have member : W (ClusterSlice.response t u) ∈ S := Or.inr
        ⟨-Real.log u,by change l≤-Real.log u; linarith,by simp [Real.exp_log up]⟩
      exact subset_closure (MeasuredCone.SumCone.gen member)
  let X := W (shiftJet t p.nuisance)-V+∑i,p.weights i • W (ClusterSlice.response t (p.nodes i))
  have Xt : X∈T := cone_add (subset_closure (MeasuredCone.SumCone.gen (Or.inl p.shiftMem)))
    (cone_sum univ _ (fun i _=>cone_scale (mem _ (p.limits i)) (p.positive i).le))
  have eq : ‖V+X‖=p.support (ClusterSlice.jet t M) := by
    rw [←p.fit,map_add,map_sum]; simp only [map_smul]
    congr 1; dsimp only [X]; abel
  change infDist (-V) T=_
  apply le_antisymm
  · apply (infDist_le_dist_of_mem Xt).trans
    rw [dist_eq_norm,show -V-X= -(V+X) by abel,norm_neg,eq]
  · apply (le_infDist ⟨_,Xt⟩).mpr
    intro q hq
    rw [dist_eq_norm,show -V-q= -(V+q) by abel,norm_neg]
    have s := bu (V+q)
    rw [map_add] at s
    have nz := pos _ hq
    have id : b V=p.support (ClusterSlice.jet t M) := bW _
    rw [←id]
    exact le_trans (by linarith only [nz]) s

theorem getPlan {n r : ℕ} (hr : 0<r) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (hn : 2*r≤n) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) :
    Nonempty (Plan (2*r) t W l) := by
  obtain ⟨m,me⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*r≠0 by omega)
  have hm : Even (m+1) := by rw [←Nat.succ_eq_add_one,←me]; exact even_two_mul r
  rw [me]
  exact designPlan hm t ti tp (by omega) W l

/-- The sharp cone-distance law for actual physical probability measures,
arbitrary positive sampling design, Hilbert whitening, and colliding population. -/
theorem allDesigns {n r : ℕ} (hr : 0<r) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (hn : 2*r≤n) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) (lp : l<0) :
    0<gamma (2*r) t W l ∧ ∀lo hi : ℝ,0<lo → lo≤hi → ∃ K h : ℝ,0<K ∧ 0<h ∧
    ∀(x w : Fin r→ℝ)(z H β : ℝ),Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) →
    (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → l≤z → 0<H → H≤h → lo≤β → β≤hi →
    |sInf (ClusterSharpDistance.values (fun i=>-t i) W l x w z (massScale x w z*profile β))/
      (gapScale x w z*β) - gamma (2*r) t W l|≤K*H := by
  obtain ⟨p⟩ := getPlan hr t ti tp hn W l
  let M := 2*r
  have hM : Even (2*r) := even_two_mul r
  let A := fun i=>-t i
  let e := pack p.escape
  let c := pack p.support
  let g := gamma (2*r) t W l
  have eq := gamma_eq (by omega : 0<2*r) t tp W l p
  have val (L : (Fin n→ℝ)→L[ℝ] ℝ) : ClusterBarrier.top (r:=r) (extend A) (pack L)=L (ClusterSlice.jet t (2*r)) := by
    have e := packedJet t L (show 0<2*r by omega)
    rw [hM.neg_one_pow,one_mul] at e; exact e
  have vanish (L : (Fin n→ℝ)→L[ℝ] ℝ) (low : ∀j : ℕ,0<j → j<2*r → L (ClusterSlice.jet t j)=0) :
      ∀j<2*r,ClusterJets.expJet (extend A) (pack L) j 0=0 := by
    intro j jlt
    cases j with
    | zero => exact packedZero t L
    | succ j =>
      have jp := Nat.zero_lt_succ j
      have h := packedJet t L jp
      rw [low _ jp jlt,mul_zero,div_eq_zero_iff] at h
      exact h.resolve_right (by positivity)
  have supP : 0<ClusterBarrier.top (r:=r) (extend A) c := (val p.support).symm ▸ p.topSupport
  have escP : 0<ClusterBarrier.top (r:=r) (extend A) e := by rw [val,p.topEscape]; norm_num
  have st (y : ℝ) (ly : l≤y) : 0≤ClusterJets.expJet (extend A) c 0 y := by
    rw [packedCurve]
    exact p.posSupport _ ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg ly)⟩
  have em := physicalMargin t tp p.escape p.posEscape l
  let v := fun i=>ClusterSlice.power t (p.nodes i)
  have remote (H : ℝ) (hp : 0<H) : ∃y : Fin p.q→ℝ,(∀j,l≤y j) ∧ ∀j k,|Real.exp (A k*y j)-v j k|≤H := by
    choose y hy ey using (fun i=>ClusterSlice.finiteApprox t tp l (p.limits i) H hp)
    exact ⟨y,hy,ey⟩
  have fit : ClusterRemoteUpper.target A (fun _=>1) p.nuisance p.weights v =
      shiftJet t p.nuisance+∑i,p.weights i • ClusterSlice.response t (p.nodes i) := by
    funext i
    simp only [ClusterRemoteUpper.target,ClusterLocalUpper.jet,A,shiftJet,one_mul,mul_one,Pi.add_apply,
      sum_apply,Pi.smul_apply,smul_eq_mul,ClusterSlice.response,Pi.sub_apply,v]
  rw [eq]
  refine ⟨p.topSupport,?_⟩
  intro lo hi hlo hhi
  have main := ClusterSharpDistance.matchedDistance hr A (fun i=>(neg_nonpos.mpr (tp i).le)) W p.nuisance p.mass p.highest
    p.weights (fun i=>(p.positive i).le) v l lo hi lp hlo hhi remote c e (embedGrid hn)
    (subgridInjective hn t ti tp) (fun v=>(packedPair p.support v).trans_le (p.dualBound v))
    (vanish _ p.lowSupport) (vanish _ p.lowEscape) supP escP st em
    (by rw [fit,p.fit,val])
  simpa only [c,val] using main

end ClusterDesignDistance