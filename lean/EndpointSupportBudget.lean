import EndpointWhitening
import EndpointAngle
open Set EndpointRaw EndpointSubgrid ClusterPlan
open scoped BigOperators
noncomputable section
namespace EndpointSupportBudget
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem jets {n m : ℕ} (hm : Even (m+1)) {t : Fin n→ℝ} (ht : Function.Injective t)
    (hp : ∀i,0<t i) (dim : m≤n) :
    LinearIndependent ℝ (fun i : Fin m => ClusterSlice.jet t (i.val+1)) := by
  classical
  let L:=lower m t (fun _=>1)
  have h := rank hm ht hp (fun _ => zero_lt_one) (by simpa using dim)
  have i : Function.Injective (L.transpose*L).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.ne'))
  have a : Function.Injective L.mulVec := by
    intro x y eq;apply i;simpa only [←Matrix.mulVec_mulVec] using congrArg L.transpose.mulVec eq
  have ind:=Matrix.mulVec_injective_iff.mp a
  have eq : L.col=(fun i : Fin m => ClusterSlice.jet t (i.val+1)) := by ext j i;simp [L,Matrix.col,lower,ClusterSlice.jet]
  rwa [eq] at ind

omit [FiniteDimensional ℝ E] in
theorem nuisance_rank {n m : ℕ} (hm : Even (m+1)) {t : Fin n→ℝ} (ht : Function.Injective t)
    (hp : ∀i,0<t i) (dim : m≤n) (W : (Fin n→ℝ) ≃L[ℝ] E) :
    Module.finrank ℝ (nspace m t W)=m := by
  have hi:=jets hm ht hp dim
  have hW:= hi.map' W.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr W.injective)
  simpa [nspace] using finrank_span_eq_card hW

theorem remote_count {n m : ℕ} (hm : Even (m+1)) {t : Fin n→ℝ} (ht : Function.Injective t)
    (hp : ∀i,0<t i) (dim : m≤n) (W : (Fin n→ℝ) ≃L[ℝ] E) {l : ℝ} (p : Plan (m+1) t W l) :
    p.q+(m+1)≤n := by
  have R:=(nspace m t W).finrank_add_finrank_orthogonal
  rw [nuisance_rank hm ht hp dim W] at R
  have h : Module.finrank ℝ E=n := by rw [←W.toLinearEquiv.finrank_eq];simp
  rw [h] at R
  have b := p.budget
  rw [show m+1-1=m by omega] at b
  omega
end EndpointSupportBudget