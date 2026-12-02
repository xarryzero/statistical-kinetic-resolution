import ClusterTheoremOne
import EndpointSubgrid

/-! The contact count uses the actual rank of the lower exponential jets. -/
open Set Finset ClusterPlan ClusterDesignDistance
open scoped BigOperators
noncomputable section
namespace ClusterSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem independent {n m} (hm : Even (m+1)) (hn : m≤n) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (W : (Fin n→ℝ) ≃L[ℝ] E) :
    LinearIndependent ℝ (fun i : Fin m=>W (ClusterSlice.jet t (i.val+1))) := by
  classical
  let f := Fin.castLE hn
  let A := (EndpointSubgrid.lower m t (fun _=>1)).submatrix f id
  have d : A.det≠0 := EndpointSubgrid.lower_ne hm ti tp (fun _=>zero_lt_one) f (Fin.castLE_injective hn)
  have inj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr d))
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have eqc : ∑j,c j • ClusterSlice.jet t (j.val+1)=0 := W.injective (by
    simpa only [map_smul,map_sum,map_zero] using hc)
  have zero : A.mulVec c = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext k
    simpa [A,Matrix.mulVec,dotProduct,EndpointSubgrid.lower,ClusterSlice.jet,mul_comm] using congrFun eqc (f k)
  exact congrFun (inj zero) i

theorem contactBound {n M : ℕ} (Mp : 0<M) (mE : Even M) (hn : M≤n) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ) (p : Plan M t W l) : p.q≤n-M := by
  have ind := independent (m:=M-1) (by simpa [Nat.sub_add_cancel Mp] using mE) (by omega) t ti tp W
  have eqN : Module.finrank ℝ (nspace (M-1) t W)=M-1 := by simpa [nspace] using finrank_span_eq_card ind
  have dim := (nspace (M-1) t W).finrank_add_finrank_orthogonal
  have orig : Module.finrank ℝ E=n := by simpa using W.toLinearEquiv.finrank_eq.symm
  have num := p.budget
  omega

end ClusterSupport