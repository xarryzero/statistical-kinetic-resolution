import EndpointOneSurplus
import ClusterRateBasis
open scoped BigOperators Topology InnerProductSpace
open Set Metric ClusterPlan ClusterStaticDesign ClusterSlice EndpointPhysicalFace EndpointRayMinimum
noncomputable section
namespace EndpointWhitening
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def P {n : ℕ} (m : ℕ) (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) :=
  ((nspace m t W)ᗮ.orthogonalProjection).comp W.toContinuousLinearMap

theorem descend {n m : ℕ} (t : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E)
    (G : (Fin n→ℝ)→L[ℝ] ℝ) (low : ∀j : Fin m,G (jet t (j.val+1))=0) :
    ∃ e : (nspace m t W)ᗮ →L[ℝ] ℝ, ∀x,e (P m t W x)=G x := by
  let N := nspace m t W
  let pr := Nᗮ.orthogonalProjection
  let u := G.comp W.symm.toContinuousLinearMap
  let e := u.comp Nᗮ.subtypeL
  refine ⟨e,?_⟩; intro x
  have ker : N≤LinearMap.ker (u : E→ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    change G (W.symm (W (jet t (i.val+1))))=0; simpa using low i
  have hy := Nᗮ.sub_orthogonalProjection_mem_orthogonal (W x)
  rw [Submodule.orthogonal_orthogonal] at hy
  have h := ker hy
  change u (W x - pr (W x))=0 at h
  rw [map_sub,sub_eq_zero] at h
  change u (pr (W x))=G x
  rw [←h]; simp [u]

omit [FiniteDimensional ℝ E] in
theorem from_candidate (v u w : E) (hu : u≠0) (hw : w≠0) {g : ℝ} (hg : 0≤g)
    (up : ∀ (q:E),q=u ∨ q=w → ∀ a : ℝ,0≤a → g≤‖v+a • q‖)
    (lo : (∃ a : ℝ,0≤a ∧ ‖v+a • u‖=g) ∨ (∃ a : ℝ,0≤a ∧ ‖v+a • w‖=g)) :
    g^2=‖v‖^2-max (gain v u) (gain v w) := by
  have hU (q : E) (h : q=u ∨ q=w) (hn : q≠0) : g^2≤‖v‖^2-gain v q := by
    obtain ⟨a,ha,he⟩ := (optimum v q hn).1
    rw [←he]; exact sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans hg) (up q h _ ha)
  have hL (q : E) (hn : q≠0) (h : ∃a : ℝ,0≤a ∧ ‖v+a • q‖=g) : ‖v‖^2-gain v q≤g^2 := by
    obtain ⟨a,ha,he⟩ := h; rw [←he]; exact (optimum v q hn).2 ⟨_,ha,rfl⟩
  apply le_antisymm
  · rcases le_total (gain v u) (gain v w) with e|e
    · simpa [max_eq_right e] using hU w (Or.inr rfl) hw
    · simpa [max_eq_left e] using hU u (Or.inl rfl) hu
  · rcases lo with h|h
    · exact (sub_le_sub_left (le_max_left _ _) _).trans (hL u hu h)
    · exact (sub_le_sub_left (le_max_right _ _) _).trans (hL w hw h)

theorem scalar_face {m : ℕ} (hm : Even (m+1)) {t : Fin ((m+1)+1)→ℝ} (ht : StrictMono t) (hp : ∀i,0<t i)
    (G : (Fin ((m+1)+1)→ℝ)→L[ℝ] ℝ) (low : ∀j : Fin m,G (jet t (j.val+1))=0) (top : 0<G (jet t (m+1)))
    {T : ℝ} (hT : 1<T) (hp' : ∀u∈Icc 0 T,0≤G (response t u)) :
    (∀u∈Icc 0 T,u≠1 → G (response t u)=0 → u=0) ∨
    (∀u∈Icc 0 T,u≠1 → G (response t u)=0 → u=T) := by
  let b := weights G
  have calcR (u : ℝ) : observed t b u=G (response t u) := evaluate G _
  have low' (j : Fin m) : ∑i,b i*EndpointAnchored.a (t i) (j.val+1)=0 := (evaluate G (jet t (j.val+1))).trans (low j)
  have top' : 0<lifted m t b 1 := by
    simp only [lifted,EndpointWitness.centre_column]; exact (evaluate G (jet t (m+1))).symm ▸ top
  have nonneg (u : ℝ) (hu : u∈Icc 0 T) : 0≤lifted m t b u := by
    by_cases e : u=1; subst u; exact top'.le
    rw [lift_eq t b low' hu.1 e,calcR]; exact mul_nonneg (EndpointRaw.scale_pos hm hu.1).le (hp' _ hu)
  have tr (u : ℝ) (hu : u∈Icc 0 T) (h1 : u≠1) (h0 : G (response t u)=0) : lifted m t b u=0 := by
    rw [lift_eq t b low' hu.1 h1,calcR,h0,mul_zero]
  exact (physical_face hm ht hp b low' top' hT nonneg).imp
    (fun z u hu h1 h0 => z u hu (tr u hu h1 h0)) (fun z u hu h1 h0 => z u hu (tr u hu h1 h0))

end EndpointWhitening
namespace EndpointWhitening
open Set Metric ClusterPlan ClusterStaticDesign ClusterSlice EndpointPhysicalFace EndpointRayMinimum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem relative {m : ℕ} (hm : Even (m+1)) {t : Fin ((m+1)+1)→ℝ} (ht : StrictMono t) (hp : ∀i,0<t i)
    (W : (Fin ((m+1)+1)→ℝ) ≃L[ℝ] E) {l : ℝ} (hl : l<0) :
    let Q := P m t W
    let v := Q (jet t (m+1))
    let q := fun u => Q (response t u)
    (ClusterDesignDistance.gamma (m+1) t W l)^2=‖v‖^2-max (gain v (q 0)) (gain v (q (Real.exp (-l)))) := by
  classical
  obtain ⟨p⟩ := designPlan hm t ht.injective hp (by omega) W l
  let N := nspace m t W
  let Q := P m t W
  let v := Q (jet t (m+1))
  let q (u : ℝ) := Q (response t u)
  let g := p.support (jet t (m+1))
  let T := Real.exp (-l)
  have hT : 1<T := Real.one_lt_exp_iff.mpr (neg_pos.mpr hl)
  have h0 : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr (zero_lt_one.trans hT).le
  have ht' : T∈Icc 0 T := right_mem_Icc.mpr (zero_lt_one.trans hT).le
  have gp : 0<g := p.topSupport
  have low (j : Fin m) : p.support (jet t (j.val+1))=0 := p.lowSupport _ (by omega) (by omega)
  obtain ⟨b,hb⟩ := descend t W p.support low
  obtain ⟨e,he⟩ := descend (m:=m) t W p.escape (fun j => p.lowEscape _ (by omega) (by omega))
  have bq (u : ℝ) (hu : u∈Icc 0 T) : 0≤b (q u) := (p.posSupport _ hu).trans_eq (hb _).symm
  have qn (u : ℝ) (hu : u∈Icc 0 T) (hne : u≠1) : q u≠0 := by
    intro h; have hh := p.posEscape u hu.1 hne
    rw [←he] at hh; change 0<e (q u) at hh; simp [h] at hh
  have qb (y : Nᗮ) : b y≤‖y‖ := by
    have hq : Q (W.symm (y:E))=y := by
      change Nᗮ.orthogonalProjection (W (W.symm (y:E)))=y
      rw [W.apply_symm_apply]; exact Submodule.orthogonalProjection_mem_subspace_eq_self y
    have h := p.dualBound (W.symm (y:E))
    rw [W.apply_symm_apply,←hb,show P m t W (W.symm (y:E))=y from hq] at h
    exact h
  have up (u : ℝ) (hu : u∈Icc 0 T) (a : ℝ) (ha : 0≤a) : g≤‖v+a • q u‖ := by
    have z := qb (v+a • q u)
    rw [map_add,map_smul,smul_eq_mul,show b v=g from hb _] at z
    exact (le_add_of_nonneg_right (mul_nonneg ha (bq u hu))).trans z
  let A := ∑ i,p.weights i • q (p.nodes i)
  let pr := Nᗮ.orthogonalProjection
  have proj_fit : pr (W (shiftJet t p.nuisance + ∑i,p.weights i • response t (p.nodes i))) = v+A := by
    have kerp : LinearMap.ker (pr : E→ₗ[ℝ] Nᗮ)=N :=
      (Submodule.ker_orthogonalProjection (K:=Nᗮ)).trans (Submodule.orthogonal_orthogonal N)
    have hN : W (shiftJet t p.nuisance)-W (jet t (m+1))∈N := by simpa [N] using p.shiftMem
    rw [←kerp] at hN
    change pr (W (shiftJet t p.nuisance) - W (jet t (m+1)))=0 at hN
    rw [map_sub,sub_eq_zero] at hN
    simp only [map_add,map_sum,map_smul,hN]; rfl
  have bound : ‖v+A‖≤g := by
    rw [←proj_fit,←show ‖W (shiftJet t p.nuisance + ∑i,p.weights i • response t (p.nodes i))‖=g from p.fit]
    exact (pr.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) Nᗮ.orthogonalProjection_norm_le)
  have allpos (i) : 0≤p.weights i*b (q (p.nodes i)) := mul_nonneg (p.positive i).le (bq _ (p.limits i))
  have hs := qb (v+A)
  have sumid : b (v+A)=g+∑i,p.weights i*b (q (p.nodes i)) := by simp [A,show b v=g from hb _,map_sum,smul_eq_mul]
  rw [sumid] at hs
  have H := hs.trans bound
  have zero : (∑i,p.weights i*b (q (p.nodes i)))=0 := le_antisymm (by linarith) (Finset.sum_nonneg (fun i _ => allpos i))
  have eqnorm : ‖v+A‖=g := by rw [zero,add_zero] at hs; exact bound.antisymm hs
  have contacts (i) : p.support (response t (p.nodes i))=0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => allpos j)).mp zero i (Finset.mem_univ i)
    exact (hb _).symm.trans ((mul_eq_zero.mp h).resolve_left (p.positive i).ne')
  have face := scalar_face hm ht hp p.support low p.topSupport hT p.posSupport
  have onezero : q 1=0 := by
    change Q (response t 1)=0
    rw [show response t 1=0 by funext i; simp [response,power],map_zero]
  have along (u : ℝ) (H : ∀z∈Icc 0 T,z≠1 → p.support (response t z)=0 → z=u) :
      ∃ a : ℝ,0≤a ∧ ‖v+a • q u‖=g := by
    let a (i : Fin p.q) := if p.nodes i=1 then 0 else p.weights i
    have rep : A = (∑i,a i) • q u := by
      rw [Finset.sum_smul]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : p.nodes i=1
      · simp [a,hi,onezero]
      · rw [show a i=p.weights i by simp [a,hi],H _ (p.limits i) hi (contacts i)]
    exact ⟨_,Finset.sum_nonneg (fun i _ => by dsimp [a]; split; exact le_rfl; exact (p.positive i).le),
      rep ▸ eqnorm⟩
  dsimp only
  rw [ClusterDesignDistance.gamma_eq (by omega) t hp W l p]
  apply from_candidate v (q 0) (q T) (qn _ h0 (by norm_num)) (qn _ ht' hT.ne') gp.le
  · intro q' e; rcases e with rfl|rfl
    · exact up _ h0
    · exact up _ ht'
  · exact face.imp (along 0) (along T)

theorem absolute {m : ℕ} (hm : Even (m+1)) {t : Fin ((m+1)+1)→ℝ} (ht : StrictMono t) (hp : ∀i,0<t i)
    (W : (Fin ((m+1)+1)→ℝ) ≃L[ℝ] E) {c : ℝ} (hc : 0<c) :
    let Q := P m t (ClusterRateBasis.offset t c W)
    let v := Q (jet t (m+1))
    let q := fun u => Q (response t u)
    (PhysicalCollision.gamma (m+1) (PhysicalCollision.expJet t W.toContinuousLinearMap c) (Ici 0)
      (PhysicalCollision.expDesign t W.toContinuousLinearMap) c)^2 =
      ‖v‖^2-max (gain v (q 0)) (gain v (q (Real.exp c))) := by
  dsimp only
  rw [ClusterRateBasis.physicalGamma (by omega) hm]
  simpa only [neg_neg] using relative hm ht hp (ClusterRateBasis.offset t c W) (neg_neg_of_pos hc)
end EndpointWhitening

