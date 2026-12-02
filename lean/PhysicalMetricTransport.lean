import ClusterRateBasis
import QuotientMetric
import ClusterSchurEnvelope
import EndpointAngle
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set Metric
open scoped InnerProductSpace Topology
noncomputable section
namespace PhysicalMetricTransport
open MeasuredCone ClusterDesignDistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma map_closed (B : E→L[ℝ] F) {S : Set E} {T : Set F}
    (h : ∀x∈S, B x∈closedCone T) {x : E} (hx : x∈closedCone S) : B x∈closedCone T := by
  refine (closure_minimal (t := B ⁻¹' closedCone T) ?_ (isClosed_closure.preimage B.continuous)) hx
  intro y hy
  change SumCone S y at hy
  change B y∈closedCone T
  induction hy with
  | zero => rw [map_zero]; exact subset_closure SumCone.zero
  | gen p => exact h _ p
  | add _ _ a b => rw [map_add]; exact cone_add a b
  | scale r hr _ ih => rw [map_smul]; exact cone_scale ih hr

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma cone_image (B : E ≃L[ℝ] F) (S : Set E) : closedCone (B '' S) = B '' closedCone S := by
  ext y
  constructor
  · intro hy
    refine ⟨B.symm y, map_closed B.symm.toContinuousLinearMap ?_ hy, B.apply_symm_apply y⟩
    rintro _ ⟨x,hx,rfl⟩; simpa using (subset_closure (SumCone.gen hx) : x∈closedCone S)
  · rintro ⟨x,hx,rfl⟩
    exact map_closed B.toContinuousLinearMap (T:=B '' S) (fun v hv => subset_closure (SumCone.gen ⟨v,hv,rfl⟩)) hx

variable (L : Submodule ℝ E) (B : E ≃L[ℝ] F)

def p := B.toContinuousLinearMap.comp L.subtypeL
def q := B.toContinuousLinearMap.comp Lᗮ.subtypeL
def A := (p L B).adjoint.comp (p L B)
def C := (p L B).adjoint.comp (q L B)
def J := (q L B).adjoint.comp (p L B)
def D := (q L B).adjoint.comp (q L B)

lemma gram (x z : L) : ⟪x,A L B z⟫_ℝ = ⟪p L B x,p L B z⟫_ℝ :=
  (p L B).adjoint_inner_right _ _

def invBlock : L ≃ₗ[ℝ] L :=
  LinearEquiv.ofInjectiveEndo (A L B).toLinearMap (by
    intro x y h
    have h0 : A L B (x-y)=0 := by rw [map_sub, sub_eq_zero]; exact h
    have hz := gram L B (x-y) (x-y)
    rw [h0,inner_zero_right,real_inner_self_eq_norm_sq] at hz
    have z : p L B (x-y)=0 := norm_eq_zero.mp (by nlinarith only [hz])
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact B.injective (z.trans (map_zero B).symm))

/-- Precision on the reference quotient, formed from the blocks of B*B. -/
def G := QuotientMetric.schur (invBlock L B) (C L B).toLinearMap (J L B).toLinearMap (D L B).toLinearMap

theorem minimize (u : Lᗮ) : IsLeast (range (fun x : L => ‖B ((x:E)+(u:E))‖^2))
    (ConeBudget.energy (G L B) u) := by
  let z := (invBlock L B).symm (C L B u)
  have hz : A L B z=C L B u := (invBlock L B).apply_symm_apply _
  have energy : ConeBudget.energy (G L B) u = ⟪u,D L B u⟫_ℝ-⟪z,C L B u⟫_ℝ := by
    change ⟪u,D L B u-J L B z⟫_ℝ=_
    rw [inner_sub_right]; dsimp only [J,C,ContinuousLinearMap.comp_apply]
    rw [(q L B).adjoint_inner_right,(p L B).adjoint_inner_right]
    exact congrArg₂ (·-·) rfl (real_inner_comm _ _)
  have value (x : L) : ‖B ((x:E)+(u:E))‖^2 =
      ConeBudget.energy (G L B) u + ‖p L B (x+z)‖^2 := by
    have symm (s t : L) : ⟪s,A L B t⟫_ℝ=⟪t,A L B s⟫_ℝ := by rw [gram, gram, real_inner_comm]
    have h := QuotientMetric.square_completion (A L B).toLinearMap (C L B).toLinearMap
      (D L B).toLinearMap symm x z u hz
    rw [energy,←real_inner_self_eq_norm_sq (p L B (x+z)),←gram]
    convert h using 1
    rw [map_add,norm_add_sq_real]
    change _ = ⟪x,A L B x⟫_ℝ + 2*⟪x,C L B u⟫_ℝ + ⟪u,D L B u⟫_ℝ
    rw [gram]; dsimp only [C,D,ContinuousLinearMap.comp_apply]
    rw [(p L B).adjoint_inner_right,(q L B).adjoint_inner_right]
    simp [p,q,real_inner_self_eq_norm_sq]
  refine ⟨⟨-z,by simpa only [neg_add_cancel,map_zero,norm_zero,zero_pow (by decide : 2≠0),add_zero] using value (-z)⟩,?_⟩
  rintro _ ⟨x,rfl⟩; dsimp only; rw [value]; linarith [sq_nonneg ‖p L B (x+z)‖]


/-- Saturating a cone by nuisance directions commutes with quotient and closure. -/
theorem saturated (S : Set E) (x : E) :
    x ∈ closedCone ((L:Set E) ∪ S) ↔
    Lᗮ.orthogonalProjection x ∈ closedCone (Lᗮ.orthogonalProjection '' S) := by
  let P := Lᗮ.orthogonalProjection
  let K := closedCone ((L:Set E) ∪ S)
  have gen (x : E) (hx : x∈L) : x∈K := subset_closure (SumCone.gen (Or.inl hx))
  have rest (x : E) : x-(P x:E)∈L := by
    have h := Lᗮ.sub_orthogonalProjection_mem_orthogonal x
    simpa only [Submodule.orthogonal_orthogonal] using h
  constructor
  · apply map_closed P
    rintro y (hy|hy)
    · have z : P y=0 := by
        change y∈LinearMap.ker (Lᗮ.orthogonalProjection:E→ₗ[ℝ]Lᗮ)
        have ker : LinearMap.ker (P:E→ₗ[ℝ]Lᗮ)=L :=
          (Submodule.ker_orthogonalProjection (K:=Lᗮ)).trans (Submodule.orthogonal_orthogonal L)
        exact ker.symm ▸ hy
      rw [z]; exact subset_closure SumCone.zero
    · exact subset_closure (SumCone.gen ⟨y,hy,rfl⟩)
  · intro hx
    have hsub : (P x:E)∈K := by
      refine map_closed Lᗮ.subtypeL ?_ hx
      rintro _ ⟨y,hy,rfl⟩
      have hr := gen _ (L.neg_mem (rest y))
      have hs : y∈K := subset_closure (SumCone.gen (Or.inr hy))
      convert cone_add hs hr using 1
      change (P y:E)=y + -(y-(P y:E)); abel
    simpa using cone_add (gen _ (rest x)) hsub

def distanceSq (S : Set E) (v : E) :=
  (infDist (-(B v)) (B '' closedCone ((L:Set E) ∪ S)))^2

/-- Attained least energy over the physical projected cone at every whitening. -/
theorem least (S : Set E) (v : E) :
    IsLeast ((fun t => ConeBudget.energy (G L B) (Lᗮ.orthogonalProjection v+t)) ''
      closedCone (Lᗮ.orthogonalProjection '' S)) (distanceSq L B S v) := by
  let P := Lᗮ.orthogonalProjection
  let T := closedCone ((L:Set E) ∪ S)
  let K := closedCone (P '' S)
  let g := infDist (-(B v)) (B '' T)
  have hT : IsClosed (B '' T) := B.toHomeomorph.isClosedMap _ isClosed_closure
  have ne : (B '' T).Nonempty := ⟨_,⟨0,subset_closure SumCone.zero,rfl⟩⟩
  have dis (y : E) : dist (-(B v)) (B y)=‖B (v+y)‖ := by
    rw [dist_eq_norm,map_add,show -B v-B y= -(B v+B y) by abel,norm_neg]
  have lb (y : E) (hy : y∈T) : g^2≤‖B (v+y)‖^2 := by
    have hh := infDist_le_dist_of_mem (x:=-(B v)) (show B y∈B '' T from ⟨y,hy,rfl⟩)
    rw [dis] at hh; exact pow_le_pow_left₀ infDist_nonneg hh 2
  have up (t : Lᗮ) (ht : t∈K) : g^2≤ConeBudget.energy (G L B) (P v+t) := by
    obtain ⟨x,eq⟩ := (minimize L B (P v+t)).1
    let y := ((x:E)+((P v+t:Lᗮ):E))-v
    have py : P y=t := by
      have z : P (x:E)=0 := by
        change (x:E)∈LinearMap.ker (Lᗮ.orthogonalProjection:E→ₗ[ℝ]Lᗮ)
        have ker : LinearMap.ker (P:E→ₗ[ℝ]Lᗮ)=L :=
          (Submodule.ker_orthogonalProjection (K:=Lᗮ)).trans (Submodule.orthogonal_orthogonal L)
        exact ker.symm ▸ x.2
      dsimp only [y]; rw [map_sub,map_add,z,zero_add]
      change Lᗮ.orthogonalProjection ((P v+t:Lᗮ):E)-P v=t
      rw [Submodule.orthogonalProjection_mem_subspace_eq_self]; abel
    have hy : y∈T := (saturated L S y).2 (py ▸ ht)
    dsimp only at eq
    have := lb y hy
    rw [show v+y=(x:E)+((P v+t:Lᗮ):E) by dsimp [y]; abel,eq] at this
    exact this
  refine ⟨?_,?_⟩
  · obtain ⟨_,⟨x,hx,rfl⟩,eq⟩ := hT.exists_infDist_eq_dist ne (-(B v))
    rw [dis] at eq
    have hx' : P x∈K := (saturated L S x).1 hx
    refine ⟨P x,hx',le_antisymm ?_ (up _ hx')⟩
    have h := (minimize L B (P v+P x)).2 (mem_range_self (L.orthogonalProjection (v+x)))
    have repr : ((L.orthogonalProjection (v+x):L):E)+((P v+P x:Lᗮ):E)=v+x := by
      rw [←map_add]; exact L.orthogonalProjection_add_orthogonalProjection_orthogonal (v+x)
    change ConeBudget.energy _ _ ≤ ‖B _‖^2 at h
    rw [repr] at h; rw [distanceSq,eq]; exact h
  · rintro _ ⟨t,ht,rfl⟩; exact up _ ht


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem nuisance_image (M : ℕ) (j : ℕ→E) :
    (PhysicalCollision.nuisance M (fun i => B (j i)) : Set F) =
       B '' (PhysicalCollision.nuisance M j : Set E) := by
  have h : {y : F | ∃ k : ℕ, 0<k ∧ k<M ∧ y=B (j k)} =
      B '' {x : E | ∃ k : ℕ, 0<k ∧ k<M ∧ x=j k} := by
    ext y; constructor
    · rintro ⟨i,hi,hm,rfl⟩; exact ⟨_,⟨i,hi,hm,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,hi,hm,rfl⟩,rfl⟩; exact ⟨i,hi,hm,rfl⟩
  unfold PhysicalCollision.nuisance
  rw [h]
  exact congrArg (fun V : Submodule ℝ F => (V:Set F))
    (Submodule.map_span B.toLinearEquiv.toLinearMap _).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem gamma_transport (M : ℕ) (j : ℕ→E) (I : Set ℝ) (f : ℝ→E) (c : ℝ) :
    (PhysicalCollision.gamma M (fun i => B (j i)) I (fun k => B (f k)) c)^2 =
    distanceSq (PhysicalCollision.nuisance M j) B (PhysicalCollision.changes I f c) (j M) := by
  have H : PhysicalCollision.changes I (fun k => B (f k)) c=B '' PhysicalCollision.changes I f c := by
    ext y; constructor
    · rintro ⟨k,hk,rfl⟩; exact ⟨_,⟨k,hk,rfl⟩,map_sub B _ _⟩
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩; exact ⟨k,hk,(map_sub B _ _).symm⟩
  unfold PhysicalCollision.gamma distanceSq
  rw [nuisance_image,H,←Set.image_union,cone_image]

/-- The distance of the whitened physical experiment and the Schur energy of
the reference projected cone agree. All raw precision blocks are constructed
from B, and both minima are attained. -/
theorem physical (M : ℕ) (j : ℕ→E) (I : Set ℝ) (f : ℝ→E) (c : ℝ) :
    let N := PhysicalCollision.nuisance M j
    let P := Nᗮ.orthogonalProjection
    let S := PhysicalCollision.changes I f c
    IsLeast ((fun t => ConeBudget.energy (G N B) (P (j M)+t)) '' closedCone (P '' S))
      ((PhysicalCollision.gamma M (fun i => B (j i)) I (fun k => B (f k)) c)^2) ∧
    IsLeast (range (fun x : N => ‖B ((x:E)+(P (j M):E))‖^2))
      (ConeBudget.energy (G N B) (P (j M))) := by
  dsimp only
  rw [gamma_transport]
  exact ⟨least _ B _ _, minimize _ B _⟩


/-- Squared local coefficient computed in the whitened norm. -/
theorem local_sq (v : E) :
    let Y := L.map B.toLinearEquiv.toLinearMap
    ‖Yᗮ.orthogonalProjection (B v)‖^2=ConeBudget.energy (G L B) (Lᗮ.orthogonalProjection v) := by
  let Y := L.map B.toLinearEquiv.toLinearMap
  let Q := Yᗮ.orthogonalProjection
  let P := Lᗮ.orthogonalProjection
  have kz : LinearMap.ker (Q : F→ₗ[ℝ]Yᗮ)=Y :=
    (Submodule.ker_orthogonalProjection (K:=Yᗮ)).trans (Submodule.orthogonal_orthogonal Y)
  have vanish (x : L) : Q (B x)=0 := by
    change B x∈LinearMap.ker (Q : F→ₗ[ℝ]Yᗮ); rw [kz]; exact ⟨x,x.2,rfl⟩
  have same : Q (B (P v))=Q (B v) := by
    have eq := congrArg (fun x=>Q (B x)) (L.orthogonalProjection_add_orthogonalProjection_orthogonal v)
    change Q (B ((L.orthogonalProjection v:E)+(P v:E)))=Q (B v) at eq
    simpa only [map_add,vanish,zero_add] using eq
  have min := minimize L B (P v)
  obtain ⟨z,he⟩ := min.1
  dsimp only at he
  change ‖Q (B v)‖^2=_
  apply le_antisymm
  · rw [←he,← same]
    have proj : Q (B ((z:E)+(P v:E)))=Q (B (P v)) := by rw [map_add,map_add,vanish,zero_add]
    rw [←proj]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_right Yᗮ.orthogonalProjection_norm_le
      (norm_nonneg _)).trans_eq (one_mul _))
  · obtain ⟨x,hx,hb⟩ := (Y.neg_mem (Y.orthogonalProjection (B (P v))).2)
    let w : L := ⟨x,hx⟩
    have hw : B (w:E) = -(Y.orthogonalProjection (B (P v)):F) := hb
    have eh : B ((w:E)+(P v:E))=(Q (B (P v)):F) := by
      rw [map_add,hw]
      have tot := Y.orthogonalProjection_add_orthogonalProjection_orthogonal (B (P v))
      change (Y.orthogonalProjection (B (P v)):F)+(Q (B (P v)):F)=_ at tot
      calc _ = -(Y.orthogonalProjection (B (P v)):F) + ((Y.orthogonalProjection (B (P v)):F)+(Q (B (P v)):F)) := congrArg (fun y=> -(Y.orthogonalProjection (B (P v)):F)+y) tot.symm
           _ = _ := by abel
    have h := min.2 (mem_range_self w)
    change ConeBudget.energy _ _ ≤ ‖B ((w:E)+(P v:E))‖^2 at h
    rw [eh] at h
    simpa only [←same] using h

/-- Normalized global squared distance with the actual local whitening coefficient.
The normalized objective is well defined also with Lean's totalized division at zero. -/
theorem normalized (M : ℕ) (j : ℕ→E) (I : Set ℝ) (f : ℝ→E) (c : ℝ) :
    let N := PhysicalCollision.nuisance M j
    let v := Nᗮ.orthogonalProjection (j M)
    let Y := N.map B.toLinearEquiv.toLinearMap
    let g := PhysicalCollision.gamma M (fun i=>B (j i)) I (fun k=>B (f k)) c
    let T := closedCone (Nᗮ.orthogonalProjection '' PhysicalCollision.changes I f c)
    IsLeast ((fun t=>ConeBudget.energy (G N B) (v+t)/ConeBudget.energy (G N B) v) '' T)
      (g^2 / ‖Yᗮ.orthogonalProjection (B (j M))‖^2) := by
  dsimp only
  rw [local_sq]
  have h := (physical B M j I f c).1
  have nn : 0 ≤ ConeBudget.energy (G (PhysicalCollision.nuisance M j) B)
      ((PhysicalCollision.nuisance M j)ᗮ.orthogonalProjection (j M)) := by
    rw [←local_sq]; positivity
  obtain ⟨t,ht,eq⟩ := h.1
  refine ⟨⟨t,ht,by dsimp only at eq ⊢; rw [eq]⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact div_le_div_of_nonneg_right (h.2 (mem_image_of_mem _ hu)) nn

/-- Absolute exponential-channel design at its physical reference rate. -/
theorem exponential {n : ℕ} (W₀ : (Fin n→ℝ) ≃L[ℝ] E) (t : Fin n→ℝ) (M : ℕ) (c : ℝ) :
    let j := PhysicalCollision.expJet t W₀.toContinuousLinearMap c
    let f := PhysicalCollision.expDesign t W₀.toContinuousLinearMap
    let N := PhysicalCollision.nuisance M j
    let v := Nᗮ.orthogonalProjection (j M)
    let W := W₀.trans B
    let g := PhysicalCollision.gamma M (PhysicalCollision.expJet t W.toContinuousLinearMap c)
      (Ici 0) (PhysicalCollision.expDesign t W.toContinuousLinearMap) c
    let T := closedCone (Nᗮ.orthogonalProjection '' PhysicalCollision.changes (Ici 0) f c)
    IsLeast ((fun u=>ConeBudget.energy (G N B) (v+u)) '' T) (g^2) ∧
    IsLeast ((fun u=>ConeBudget.energy (G N B) (v+u)/ConeBudget.energy (G N B) v) '' T)
      (g^2 / ‖(N.map B.toLinearEquiv.toLinearMap)ᗮ.orthogonalProjection (W
        (fun i=>(-t i)^M*Real.exp (-t i*c)/(Nat.factorial M:ℝ)))‖^2) := by
  exact ⟨(physical B M _ (Ici 0) _ c).1, normalized B M _ (Ici 0) _ c⟩


/-- Attained fixed-design maximum in the primitive positive raw block class. -/
theorem endpoint_maximum {N : Type*} [Fintype N] (L₀ : Type*) [NormedAddCommGroup L₀]
    [InnerProductSpace ℝ L₀] [FiniteDimensional ℝ L₀]
    {m : ℕ} (hm : Even (m+1)) {t sc : N→ℝ} (ht : Function.Injective t)
    (hp : ∀i,0<t i) (hw : ∀i,0<sc i) (dim : m+2≤Fintype.card N)
    {T l u : ℝ} (hT : 1≤T) (lp : 0<l) (lu : l≤u) :
    let V:=EndpointRaw.phys m t sc
    let v:=EndpointAperture.unit (V 1)
    let c:=min (EndpointAperture.pair V 1 0) (EndpointAperture.pair V 1 T)
    let S:={w | w∈EndpointCone.closedSpan (V '' EndpointCone.interiorSites T) ∧ ‖w‖=1}
    IsGreatest ((fun x:ℝ=>x⁻¹) '' ClusterSchurEnvelope.rawRatios L₀ l u v S)
      ((BudgetDistortion.worstSq l u c)⁻¹) := by
  let V:=EndpointRaw.phys m t sc
  have pos (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0<EndpointAperture.gram V x y :=
    EndpointAngle.positive hm ht hp hw (by omega) hx hy
  have nz (x : ℝ) (hx : 0≤x) : V x≠0 := by
    intro z; have zz:=pos x x hx hx; simp [EndpointAperture.gram,z] at zz
  have nn (x : ℝ) (hx : 0≤x) : 0≤EndpointAperture.pair V 1 x := by
    rw [EndpointAperture.pair_formula]
    exact div_nonneg (pos _ _ zero_le_one hx).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have one : EndpointAperture.pair V 1 0≤1 := by
    simpa only [EndpointAperture.pair,EndpointAperture.unit_norm (nz 0 le_rfl),
      EndpointAperture.unit_norm (nz 1 zero_le_one),mul_one] using
      real_inner_le_norm (EndpointAperture.unit (V 1)) (EndpointAperture.unit (V 0))
  exact ClusterSchurEnvelope.reciprocal lp lu (le_min (nn 0 le_rfl) (nn T (zero_le_one.trans hT)))
    ((min_le_left _ _).trans one) _ _ (EndpointCone.finite_sharp hm ht hp hw dim hT lp lu)

end PhysicalMetricTransport