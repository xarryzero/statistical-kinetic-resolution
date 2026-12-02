import ClusterDesignDistance
import PhysicalCollision

/-! Moving the reference to zero is an invertible diagonal change of measured
coordinates. This module proves the actual cone and jet formulas before using
the uniform law, including all signs in the lower jets. -/
open Set Finset Metric MeasureTheory ClusterPlan
open scoped BigOperators
noncomputable section
namespace ClusterRateBasis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def diag {n : ℕ} (t : Fin n→ℝ) (c : ℝ) : (Fin n→ℝ) ≃L[ℝ] (Fin n→ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i=>Real.exp (-t i*c)*v i
      invFun := fun v i=>v i/Real.exp (-t i*c)
      left_inv := fun v=>funext (fun i=>by field_simp)
      right_inv := fun v=>funext (fun i=>by field_simp)
      map_add' := fun v w=>funext (fun i=>by simp [mul_add])
      map_smul' := fun a v=>funext (fun i=>by simp [mul_left_comm]) }

def offset {n : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) :=
  (diag t c).trans W

omit [FiniteDimensional ℝ E] in
theorem atJet {n : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (j : ℕ) :
    PhysicalCollision.expJet t W.toContinuousLinearMap c j =
       ((-1:ℝ)^j) • offset t c W (ClusterSlice.jet t j) := by
  rw [←map_smul]
  apply W.injective.eq_iff.mpr
  funext i
  change (-t i)^j * Real.exp (-t i*c)/(j.factorial:ℝ) =
    Real.exp (-t i*c)*((-1:ℝ)^j * EndpointAnchored.a (t i) j)
  rw [neg_eq_neg_one_mul (t i),mul_pow]
  unfold EndpointAnchored.a
  ring

omit [FiniteDimensional ℝ E] in
theorem atOffset {n : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (y : ℝ) :
    PhysicalCollision.expDesign t W.toContinuousLinearMap (c+y) =
    offset t c W (fun i=>Real.exp (-t i*y)) := by
  apply congrArg W
  funext i
  change Real.exp (-t i*(c+y)) = Real.exp (-t i*c)*Real.exp (-t i*y)
  rw [mul_add,Real.exp_add]

omit [FiniteDimensional ℝ E] in
theorem atResponse {n : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (y : ℝ) :
    PhysicalCollision.expDesign t W.toContinuousLinearMap (c+y) -
    PhysicalCollision.expDesign t W.toContinuousLinearMap c =
    offset t c W (ClusterSlice.response t (Real.exp (-y))) := by
  rw [atOffset,show PhysicalCollision.expDesign t W.toContinuousLinearMap c =
    offset t c W (fun _=>1) by simpa using atOffset t c W 0,←map_sub]
  apply congrArg (offset t c W)
  funext i
  simp only [ClusterSlice.response,ClusterSlice.power,Pi.sub_apply,←Real.exp_mul]
  ring_nf

omit [FiniteDimensional ℝ E] in
theorem physicalGamma {n M : ℕ} (Mp : 0<M) (ev : Even M) (t : Fin n→ℝ) (c : ℝ)
    (W : (Fin n→ℝ) ≃L[ℝ] E) :
    PhysicalCollision.gamma M (PhysicalCollision.expJet t W.toContinuousLinearMap c) (Ici 0)
      (PhysicalCollision.expDesign t W.toContinuousLinearMap) c =
    ClusterDesignDistance.gamma M t (offset t c W) (-c) := by
  let A := offset t c W
  have eqN : PhysicalCollision.nuisance M (PhysicalCollision.expJet t W.toContinuousLinearMap c) =
      ClusterPlan.nspace (M-1) t A := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,jp,jm,rfl⟩
      rw [atJet]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨j-1,by omega⟩,by change A (ClusterSlice.jet t (j-1+1))=A (ClusterSlice.jet t j); rw [Nat.sub_add_cancel jp]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have mem : PhysicalCollision.expJet t W.toContinuousLinearMap c (j.val+1) ∈
          PhysicalCollision.nuisance M (PhysicalCollision.expJet t W.toContinuousLinearMap c) :=
        Submodule.subset_span ⟨j.val+1,by omega,by have := j.isLt; omega,rfl⟩
      rw [atJet] at mem
      exact (Submodule.smul_mem_iff _ (by positivity : (-1:ℝ)^(j.val+1)≠0)).mp mem
  have eqR : PhysicalCollision.changes (Ici 0) (PhysicalCollision.expDesign t W.toContinuousLinearMap) c =
      (fun y=>A (ClusterSlice.response t (Real.exp (-y)))) '' Ici (-c) := by
    ext v
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k-c,by change 0≤k at hk; change -c≤_; linarith,
        by simpa only [add_sub_cancel] using (atResponse t c W (k-c)).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨c+y,by change -c≤y at hy; change (0:ℝ)≤c+y; linarith,atResponse t c W y⟩
  unfold PhysicalCollision.gamma ClusterDesignDistance.gamma ClusterDesignDistance.generators
  rw [atJet,ev.neg_one_pow,one_smul,eqN,eqR]

end ClusterRateBasis