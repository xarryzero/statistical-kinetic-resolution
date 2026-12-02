import ClusterPhysicalSites

/-! Exact criterion for the raw top jet to be sharp after all lower jets
have been removed and every admissible remote generator has been tested. -/
open Set Metric
open scoped InnerProductSpace
noncomputable section
namespace ClusterJetCriterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem iff_generators (N : Submodule ℝ E) (R : Set E) (V : E) :
    let P := Nᗮ.orthogonalProjection
    infDist (-V) (MeasuredCone.closedCone ((N:Set E) ∪ R))=‖P V‖ ↔
    ∀y∈R,0≤⟪P V,P y⟫_ℝ := by
  let P := Nᗮ.orthogonalProjection
  let v : E := (P V : E)
  let k := v-V
  let T := MeasuredCone.closedCone ((N:Set E) ∪ R)
  have km : k∈N := by
    have h := Nᗮ.sub_orthogonalProjection_mem_orthogonal V
    rw [Submodule.orthogonal_orthogonal] at h
    simpa only [neg_sub] using N.neg_mem h
  have kt : k∈T := subset_closure (MeasuredCone.SumCone.gen (Or.inl km))
  have conv : Convex ℝ T := by
    apply Convex.closure
    intro x hx y hy a b ha hb _
    exact MeasuredCone.SumCone.add (.scale a ha hx) (.scale b hb hy)
  have zero (x : E) (hx : x∈N) : ⟪v,x⟫_ℝ=0 :=
    (real_inner_comm ..).trans ((P V).property x hx)
  have pv (x : E) : ⟪P V,P x⟫_ℝ=⟪v,x⟫_ℝ :=
    Submodule.inner_orthogonalProjection_eq_of_mem_left Nᗮ (P V) x
  have dx : -V-k= -v := by dsimp [k]; abel
  have dr : ‖-V-k‖=‖P V‖ := by rw [dx,norm_neg];rfl
  have canon : (‖P V‖=infDist (-V) T) ↔ ∀w∈T,0≤⟪v,w⟫_ℝ := by
    rw [←dr,infDist_eq_iInf]
    simp only [dist_eq_norm]
    rw [norm_eq_iInf_iff_real_inner_le_zero conv kt]
    simp only [dx,inner_neg_left,inner_sub_right,zero k km,neg_zero,sub_zero,neg_nonpos]
  constructor
  · intro eq y hy
    rw [pv]
    exact canon.mp eq.symm _ (subset_closure (MeasuredCone.SumCone.gen (Or.inr hy)))
  · intro test
    apply (canon.mpr ?_).symm
    let b := innerSL ℝ v
    apply MeasuredCone.cone_positive b
    rintro y (hy|hy)
    · exact (zero y hy).ge
    · exact (pv y).subst (test y hy)

theorem physical {n M : ℕ} (t : Fin n→ℝ) (c : ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) :
    let f := PhysicalCollision.expDesign t W.toContinuousLinearMap
    let J := PhysicalCollision.expJet t W.toContinuousLinearMap c
    let N := PhysicalCollision.nuisance M J
    let P := Nᗮ.orthogonalProjection
    PhysicalCollision.gamma M J (Ici 0) f c=‖P (J M)‖ ↔
      ∀y : ℝ,0≤y → 0≤⟪P (J M),P (f y-f c)⟫_ℝ := by
  dsimp only
  unfold PhysicalCollision.gamma
  simpa only [PhysicalCollision.changes,Set.forall_mem_image,Set.mem_Ici] using iff_generators
    (PhysicalCollision.nuisance M (PhysicalCollision.expJet t W.toContinuousLinearMap c))
    (PhysicalCollision.changes (Ici 0) (PhysicalCollision.expDesign t W.toContinuousLinearMap) c)
    (PhysicalCollision.expJet t W.toContinuousLinearMap c M)

end ClusterJetCriterion