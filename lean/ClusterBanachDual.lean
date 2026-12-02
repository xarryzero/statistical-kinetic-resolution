import ClusterKernelPlan

/-! Explicit maximum over all unit-dual measured scores for the general norm;
the proof uses the canonical quotient norm and an attained minimum-norm lift. -/
open Set Metric ClusterBanachPlan ClusterBanachTaylor
noncomputable section
namespace ClusterBanachDual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance closedN (N : Submodule ℝ E) : IsClosed (N:Set E) := N.closed_of_finiteDimensional

theorem weak (N : Submodule ℝ E) (V : E) (R : Set E) (b : E→L[ℝ]ℝ) (bn : ‖b‖≤1)
    (nz : N≤LinearMap.ker (b:E→ₗ[ℝ]ℝ)) (pos : ∀x∈R,0≤b x) :
    b V ≤ infDist (-(P N V)) (MeasuredCone.closedCone ((P N) '' R)) := by
  let Q := P N
  let L := (N.liftQ (b:E→ₗ[ℝ]ℝ) nz).toContinuousLinearMap
  let T := MeasuredCone.closedCone (Q '' R)
  have eq (x : E) : L (Q x)=b x := rfl
  have lp (y : E ⧸ N) : L y≤‖y‖ := by
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    obtain ⟨d,dm,extreme⟩ := minLift N x
    have zz : b d=0 := nz dm
    calc L (N.mkQ x) = b (x+d) := by rw [map_add,zz,add_zero];rfl
         _ ≤ ‖x+d‖ := (le_abs_self _).trans ((b.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right bn (norm_nonneg (x+d))))
         _ = _ := extreme
  have onT : ∀x∈T,0≤L x := MeasuredCone.cone_positive L (by rintro _ ⟨y,hy,rfl⟩;exact pos _ hy)
  have zer : (0 : E ⧸ N)∈T := subset_closure MeasuredCone.SumCone.zero
  apply (le_infDist ⟨_,zer⟩).mpr
  intro x hx
  rw [dist_eq_norm,show -(P N) V-x= -(Q V+x) by dsimp [Q];abel,norm_neg]
  have h := lp (Q V+x)
  rw [map_add,eq] at h
  linarith only [h,onT x hx]

def admissible (M : ℕ) (B : ℕ→E) (F : ℝ→E) (K : Set ℝ) : Set (E→L[ℝ]ℝ) :=
  {b | ‖b‖≤1 ∧ (∀j,0<j → j<M → b (B j)=0) ∧ ∀s∈K,0≤b (F s-F 0)}

theorem formula {M : ℕ} (Mp : 0<M) (F : ℝ→E) (K U : Set ℝ) (kc : IsCompact K)
    (k0 : 0∈K) (ct : ContinuousOn F K) (cv : Convex ℝ U) (un : U∈nhds (0:ℝ))
    (reg : ContDiffOn ℝ M F U) (u : E→L[ℝ] ℝ)
    (uz : ∀j,0<j→j<M→u (J F U j)=0) (up : 0<u (J F U M)) (pos : ∀x∈K,x≠0→0<u (F x-F 0)) :
    IsGreatest ((fun b:E→L[ℝ]ℝ=>b (J F U M)) '' admissible M (J F U) F K)
      (ClusterKernelPlan.gamma M (J F U) F K) := by
  let B := J F U
  let N := ClusterKernelPlan.lowest M B
  let V := B M
  let R := (fun x=> F x-F 0) '' K
  have mem (j : ℕ) (jp : 0<j) (jm : j<M) : B j∈N := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    exact Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩
  have kills (b : E→L[ℝ]ℝ) (low : ∀j,0<j→j<M→b (B j)=0) : N≤LinearMap.ker (b:E→ₗ[ℝ]ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact low _ (by omega) (by have := i.isLt;omega)
  obtain ⟨b,bn,bN,bR,bV,_,_⟩ := ClusterBanachSlice.compactPlan Mp F K U kc k0 ct cv un reg N mem u (kills u uz) up pos
  refine ⟨⟨b,⟨bn,fun j jp jm=>bN _ (mem j jp jm),bR⟩,bV⟩,?_⟩
  rintro _ ⟨g,⟨gn,gz,gs⟩,rfl⟩
  exact weak N V R g gn (kills g gz) (by rintro _ ⟨x,hx,rfl⟩;exact gs x hx)

end ClusterBanachDual