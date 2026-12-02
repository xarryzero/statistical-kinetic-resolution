import ClusterStaticDesign
import StaticProjection

/-! Construct the matched static data on every finite positive distinct Laplace
design, using the compact physical slice and Hilbert projection. -/
open Finset Set ClusterStaticDesign ClusterSlice
open scoped BigOperators
noncomputable section
namespace ClusterPlan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def nspace {n : ℕ} (m : ℕ) (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) :=
  Submodule.span ℝ (Set.range (fun i : Fin m=> W (ClusterSlice.jet t (i.val+1))))

def shiftJet {M n : ℕ} (t : Fin n→ℝ) (u : Fin (M+1)→ℝ) (i : Fin n) :=
  ∑j : Fin (M+1),((-t i)^j.val/(j.val.factorial:ℝ))*u j

def putJet {m : ℕ} (x : Fin m→ℝ) : Fin ((m+1)+1)→ℝ :=
  Fin.cons 0 (Fin.snoc (fun j => (-1:ℝ)^(j.val+1)*x j) 1)

theorem putJet_top {m} (x : Fin m→ℝ) : putJet x (Fin.last (m+1))=1 := by
  change putJet x (Fin.last m).succ=1
  unfold putJet
  rw [Fin.cons_succ,Fin.snoc_last]

theorem shiftJet_eq {n m} (t : Fin n→ℝ) (x : Fin m→ℝ) (hM : Even (m+1)) :
    shiftJet t (putJet x)=ClusterSlice.jet t (m+1)+(∑j,x j • ClusterSlice.jet t (j.val+1)) := by
  funext i
  rw [shiftJet,Fin.sum_univ_succ]
  simp only [putJet,Fin.cons_zero,mul_zero,Fin.cons_succ,
    zero_add,Fin.val_succ]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,
    Fin.val_last,Fin.coe_castSucc,mul_one,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul,ClusterSlice.jet,EndpointAnchored.a]
  rw [hM.neg_pow]
  rw [add_comm]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    rw [←neg_one_mul (t i),mul_pow]
    have sq : (-1:ℝ)^(j.val+1)*(-1)^(j.val+1)=1 := by
      rw [←mul_pow]; norm_num
    calc
      _ = ((-1:ℝ)^(j.val+1)*(-1)^(j.val+1)) *
        (x j*(((j.val+1).factorial:ℝ)⁻¹*t i^(j.val+1))) := by ring
      _ = _ := by rw [sq,one_mul]

/-- Public mathematical content of the static design. Coefficient lists over
the physical survival points include the infinite-rate endpoint u=0. -/
structure Plan {n : ℕ} (M : ℕ) (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) where
  escape : (Fin n→ℝ)→L[ℝ] ℝ
  support : (Fin n→ℝ)→L[ℝ] ℝ
  dualBound : ∀x,support x≤‖W x‖
  lowEscape : ∀j : ℕ,0<j → j<M → escape (jet t j)=0
  lowSupport : ∀j : ℕ,0<j → j<M → support (jet t j)=0
  topEscape : escape (jet t M)=1
  topSupport : 0<support (jet t M)
  posEscape : ∀u : ℝ,0≤u → u≠1 → 0<escape (response t u)
  posSupport : ∀u∈Set.Icc 0 (Real.exp (-l)),0≤support (response t u)
  q : ℕ
  budget : q+1≤Module.finrank ℝ (nspace (M-1) t W)ᗮ
  weights : Fin q→ℝ
  positive : ∀i,0<weights i
  nodes : Fin q→ℝ
  limits : ∀i, nodes i∈Set.Icc 0 (Real.exp (-l))
  nuisance : Fin (M+1)→ℝ
  mass : nuisance 0=0
  highest : nuisance (Fin.last M)=1
  shiftMem : W (shiftJet t nuisance)-W (jet t M)∈nspace (M-1) t W
  fit : ‖W (shiftJet t nuisance + ∑j,weights j • response t (nodes j))‖ =
    support (jet t M)

theorem designPlan {n m : ℕ} (hm : Even (m+1)) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (hn : m+1≤n) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) :
    Nonempty (Plan (m+1) t W l) := by
  classical
  obtain ⟨L,jz,jt,col,pos⟩ := staticEscape hm t ti tp hn
  let N := nspace m t W
  let pr := Nᗮ.orthogonalProjection
  let P := pr.comp W.toContinuousLinearMap
  let V := W (jet t (m+1))
  let u := L.comp W.symm.toContinuousLinearMap
  let e := u.comp Nᗮ.subtypeL
  let S := slice t m P e l
  let Z := Set.Icc 0 (Real.exp (-l))
  let R := (fun z=>W (response t z)) '' Z
  have jmem (i : Fin m) : W (jet t (i.val+1))∈N := Submodule.subset_span ⟨i,rfl⟩
  have kerp : LinearMap.ker (pr : E→ₗ[ℝ] Nᗮ)=N :=
    (Submodule.ker_orthogonalProjection (K:=Nᗮ)).trans (Submodule.orthogonal_orthogonal N)
  have jP (j : Fin m) : P (jet t (j.val+1))=0 := by
    change W (jet t (j.val+1)) ∈ LinearMap.ker (pr : E→ₗ[ℝ] Nᗮ)
    rw [kerp]; exact jmem j
  have kernU : N≤LinearMap.ker (u : E→ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (W.symm (W (jet t (i.val+1))))=0
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using jz i
  have eqP (x : Fin n→ℝ) : e (P x)=L x := by
    have inh := Nᗮ.sub_orthogonalProjection_mem_orthogonal (W x)
    rw [Submodule.orthogonal_orthogonal] at inh
    have h := kernU inh
    change u (W x - Nᗮ.orthogonalProjection (W x))=0 at h
    rw [map_sub,sub_eq_zero] at h
    change u (pr (W x))=L x
    rw [←h]; simp [u]
  have colpos (z : ℝ) (hz : z∈Z) : 0<e (P (ClusterSlice.col t m z)) := (col z hz.1).trans_eq (eqP _).symm
  obtain ⟨Sc,Sn,lev⟩ := compactSlice t tp m P e l colpos
  have topP : 0<e (pr V) := by change 0<e (P (jet t (m+1))); rw [eqP,jt]; norm_num
  have gen (y : E) (hy : y∈R) : pr y∈MeasuredCone.closedCone S := by
    obtain ⟨z,hz,rfl⟩ := hy
    by_cases z1 : z=1
    · subst z
      have c1 : power t 1 = fun _=>1 := funext (fun i=>by simp [power])
      simp only [response,c1,sub_self,map_zero]
      exact subset_closure MeasuredCone.SumCone.zero
    · obtain ⟨α,ap,αeq⟩ := normalizedPhysical hm t P e jP hz.1 z1 (colpos z hz)
      have el : normalized t m P e z∈S := ⟨z,hz,rfl⟩
      change P (response t z)∈_
      have id : P (response t z)=α⁻¹ • normalized t m P e z := by rw [αeq,smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
      rw [id]; exact subset_closure (MeasuredCone.SumCone.scale _ (inv_nonneg.mpr ap.le) (MeasuredCone.SumCone.gen el))
  have orig (y : Nᗮ) (hy : y∈S) : (∃ v : ℝ, 0<v ∧ y=v • pr V) ∨
        ∃ v∈R,∃ k : ℝ,0<k ∧ y=k • pr v := by
    obtain ⟨z,hz,rfl⟩ := hy
    by_cases z1 : z=1
    · subst z
      exact Or.inl ⟨_,inv_pos.mpr topP,center t m P e⟩
    · obtain ⟨α,ap,αeq⟩ := normalizedPhysical hm t P e jP hz.1 z1 (colpos z hz)
      exact Or.inr ⟨_,⟨z,hz,rfl⟩,α,ap,αeq⟩
  obtain ⟨b,bb,bN,bR,bV,Dp,q,qb,p,y,py,localY,hits,matchV⟩ :=
    StaticProjection.match_plan N V R S Sc Sn e lev topP orig gen
  let support := b.comp W.toContinuousLinearMap
  have sp (j : Fin m) : support (jet t (j.val+1))=0 := bN _ (jmem j)
  have allJ (f : (Fin n→ℝ)→L[ℝ] ℝ) (h : ∀i : Fin m, f (jet t (i.val+1))=0) :
      ∀j : ℕ,0<j → j<m+1 → f (jet t j)=0 := by
    intro j jpos jlt
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
    exact h ⟨i,by omega⟩
  have sites (i : Fin q) : ∃ z∈Z, W (response t z) = y i := (py i).2.1
  choose z hz zy using sites
  obtain ⟨k,ke⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hits
  have fit : ‖W (shiftJet t (putJet k) + ∑i,p i • response t (z i))‖=support (jet t (m+1)) := by
    rw [shiftJet_eq t k hm]
    simp only [map_add,map_sum,map_smul,zy]
    rw [ke]
    exact matchV.trans bV.symm
  refine ⟨⟨L,support,fun v=>bb (W v),allJ L jz,allJ support sp,jt,?_,pos,?_,
    q,by simpa [N] using qb,p,fun i=>(py i).1,z,hz,putJet k,rfl,putJet_top k,?_,fit⟩⟩
  · change 0<b V; rwa [bV]
  · intro z hz
    exact bR _ ⟨z,hz,rfl⟩
  · rw [shiftJet_eq t k hm,map_add,add_sub_cancel_left,map_sum]
    simpa only [Nat.add_sub_cancel,map_smul,ke] using hits

end ClusterPlan