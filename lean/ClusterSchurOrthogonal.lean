import ClusterSchurEnvelope
import ClusterJetCriterion
open Set
open scoped InnerProductSpace
noncomputable section
namespace ClusterSchurOrthogonal
open ClusterSchurInverse QuotientMetric ConeBudget
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def block (N U : Submodule ℝ E) (W : E→ₗ[ℝ] E) : U→ₗ[ℝ] N :=
  N.orthogonalProjection.toLinearMap.comp (W.comp U.subtype)

theorem pairing (N U : Submodule ℝ E) (W : E→ₗ[ℝ] E) (x : N) (y : U) :
    ⟪x,block N U W y⟫_ℝ=⟪(x:E),W y⟫_ℝ := N.inner_orthogonalProjection_eq_of_mem_left x _

theorem raw_eq (N : Submodule ℝ E) {W : E→ₗ[ℝ] E} {l u : ℝ} (hw : MetricBounds W l u) (x : N) (y : Nᗮ) :
    raw (block N N W) (block N Nᗮ W) (block Nᗮ Nᗮ W) x y = energy W ((x:E)+y) := by
  simp only [raw,energy,form,pairing,map_add,inner_add_left,inner_add_right]
  have S : ⟪(y:E),W x⟫_ℝ=⟪(x:E),W y⟫_ℝ := hw.symm _ _
  rw [S];ring

def blocks (N : Submodule ℝ E) {W : E→ₗ[ℝ] E} {l u : ℝ} (hw : MetricBounds W l u) :
    Data N Nᗮ l u where
  A := block N N W
  C := block N Nᗮ W
  D := block Nᗮ Nᗮ W
  J := block Nᗮ N W
  bounds := by
    intro x y
    rw [raw_eq N hw]
    have h := hw.bounds ((x:E)+y)
    rw [real_inner_self_eq_norm_sq,norm_add_sq_real,y.property _ x.property,mul_zero,add_zero] at h
    exact h
  adjA := fun x y=>by rw [pairing,pairing];exact hw.symm _ _
  adjD := fun x y=>by rw [pairing,pairing];exact hw.symm _ _
  adjJ := fun x y=>by rw [pairing,pairing];exact hw.symm _ _

def whole {W : E→ₗ[ℝ] E} {l u : ℝ} (lp : 0<l) (hw : MetricBounds W l u) : E≃ₗ[ℝ]E :=
  LinearEquiv.ofInjectiveEndo W (by
    intro x y eq
    by_contra ne
    have z : W (x-y)=0 := by rw [map_sub,eq,sub_self]
    have h := (hw.bounds (x-y)).1
    change l*⟪x-y,x-y⟫_ℝ≤⟪x-y,W (x-y)⟫_ℝ at h
    rw [z,inner_zero_right] at h
    exact (not_lt_of_ge h) (mul_pos lp (real_inner_self_pos.mpr (sub_ne_zero.mpr ne))))

theorem equivariant (N : Submodule ℝ E) {W : E→ₗ[ℝ] E} {l u : ℝ} (hw : MetricBounds W l u) (b:E) :
    (blocks N hw).full (N.orthogonalProjection b,Nᗮ.orthogonalProjection b)=
        (N.orthogonalProjection (W b),Nᗮ.orthogonalProjection (W b)) := by
  apply Prod.ext
  · change N.orthogonalProjection (W (N.orthogonalProjection b))+N.orthogonalProjection (W (Nᗮ.orthogonalProjection b))=_
    rw [←map_add,←map_add,N.orthogonalProjection_add_orthogonalProjection_orthogonal]
  · change Nᗮ.orthogonalProjection (W (N.orthogonalProjection b))+Nᗮ.orthogonalProjection (W (Nᗮ.orthogonalProjection b))=_
    rw [←map_add,←map_add,N.orthogonalProjection_add_orthogonalProjection_orthogonal]

/-- Start from one raw SPD precision W on the original space and one genuine
nuisance subspace N. The compressed raw inverse on its orthogonal complement
equals the inverse of the induced Schur precision. -/
theorem inverse_principal (N : Submodule ℝ E) {W : E→ₗ[ℝ] E} {l u : ℝ}
    (lp : 0<l) (hw : MetricBounds W l u) :
    block Nᗮ Nᗮ (whole lp hw).symm.toLinearMap=((blocks N hw).Ge lp).symm.toLinearMap := by
  apply LinearMap.ext
  intro y
  let d := blocks N hw
  let R := (whole lp hw).symm (y:E)
  have WY : W R=y := (whole lp hw).apply_symm_apply y
  have py : N.orthogonalProjection (y:E)=0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr y.property
  have q : d.W lp (N.orthogonalProjection R,Nᗮ.orthogonalProjection R)=(0,y) := by
    change d.full (_,_)=_
    rw [show d=blocks N hw from rfl,equivariant,WY,py,Nᗮ.orthogonalProjection_mem_subspace_eq_self]
  have eq:=congrArg Prod.snd ((d.W lp).symm_apply_eq.mpr q.symm)
  have k := congrFun (congrArg DFunLike.coe (d.inverse_principal lp)) y
  change Nᗮ.orthogonalProjection R=(d.Ge lp).symm y
  exact eq.symm.trans k

theorem projected_minimum (N : Submodule ℝ E) {W : E→ₗ[ℝ] E} {l u : ℝ}
    (lp : 0<l) (hw : MetricBounds W l u) (v : Nᗮ) :
    IsLeast (Set.range (fun x:N=>energy W ((x:E)+v))) (energy ((blocks N hw).G lp) v) := by
  simpa only [←raw_eq N hw] using (blocks N hw).minimum lp v

end ClusterSchurOrthogonal
