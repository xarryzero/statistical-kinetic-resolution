import ClusterBanachTaylor


/-! Compact positive-witness slice for a general finite-dimensional measured
curve and arbitrary data norm. The sole analytic input at the centre is
derived by the vector Taylor theorem in the local smooth chart. -/
open Set Finset Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ClusterBanachSlice
open ClusterBanachPlan ClusterBanachTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance closedN (N : Submodule ℝ E) : IsClosed (N:Set E) := N.closed_of_finiteDimensional

theorem compactPlan {M : ℕ} (Mp : 0<M) (f : ℝ→E) (K U : Set ℝ)
    (kc : IsCompact K) (k0 : 0∈K) (ct : ContinuousOn f K)
    (cv : Convex ℝ U) (un : U∈𝓝 (0:ℝ)) (reg : ContDiffOn ℝ M f U)
    (N : Submodule ℝ E) (jm : ∀j,0<j → j<M → J f U j∈N)
    (u : E→L[ℝ] ℝ) (nz : N≤LinearMap.ker (u : E→ₗ[ℝ] ℝ))
    (top : 0<u (J f U M)) (pos : ∀x∈K,x≠0 → 0<u (f x-f 0)) :
    let V := J f U M
    let R := (fun y=>f y-f 0) '' K
    let T := MeasuredCone.closedCone ((P N) '' R)
    let γ := infDist (-(P N V)) T
    ∃b : E→L[ℝ] ℝ, ‖b‖≤1 ∧ (∀x∈N,b x=0) ∧ (∀y∈K,0≤b (f y-f 0)) ∧ b V=γ ∧ 0<γ ∧
      ∃m : ℕ,m+1≤Module.finrank ℝ (E ⧸ N) ∧ ∃w y : Fin m→ℝ,
        (∀i,0<w i ∧ y i∈K ∧ b (f (y i)-f 0)=0) ∧
        ∃d∈N, ‖V+d+∑i,w i • (f (y i)-f 0)‖=γ := by
  classical
  let Q := P N
  let V := J f U M
  let A := fun x=>f x-f 0
  let R := A '' K
  let e := (N.liftQ (u:E→ₗ[ℝ]ℝ) nz).toContinuousLinearMap
  have eval (y : E) : e (Q y)=u y := rfl
  have etop : 0<e (Q V) := top
  have van (j : ℕ) (jp : 0<j) (jm' : j<M) : Q (J f U j)=0 := (Submodule.Quotient.mk_eq_zero N).mpr (jm _ jp jm')
  have lim := topLimit Mp f U cv un reg Q van
  let F := fun x=>(e (Q (A x)))⁻¹ • Q (A x)
  let G := Function.update F 0 ((e (Q V))⁻¹ • Q V)
  let S := G '' K
  have cent : ContinuousAt G 0 := continuousAt_update_same.mpr (normalizedLimit (M:=M) (fun x=>Q (A x)) e _ etop.ne' lim)
  have cont : ContinuousOn G K := by
    intro x hx
    by_cases z : x=0
    · exact z ▸ cent.continuousWithinAt
    · apply (continuousWithinAt_update_of_ne z).mpr
      have qcont : ContinuousWithinAt (fun y=>Q (A y)) K x := Q.continuous.continuousAt.comp_continuousWithinAt
        ((ct x hx).sub continuousWithinAt_const)
      exact ((e.continuous.continuousAt.comp_continuousWithinAt qcont).inv₀ (pos x hx z).ne').smul qcont
  have lev : ∀x∈S,e x=1 := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases z : x=0
    · subst x;simp [G,etop.ne']
    · simp [G,Function.update_of_ne z,F,(show e (Q (A x))≠0 from (pos x hx z).ne')]
  have ori : ∀x∈S,(∃d : ℝ,0<d ∧ x=d • Q V) ∨ ∃y∈R,∃d : ℝ,0<d ∧ x=d • Q y := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases z : x=0
    · subst x;exact Or.inl ⟨_,inv_pos.mpr etop,Function.update_self ..⟩
    · exact Or.inr ⟨A x,⟨x,hx,rfl⟩,_,inv_pos.mpr (pos x hx z),Function.update_of_ne z ..⟩
  have gen : ∀y∈R,Q y∈MeasuredCone.closedCone S := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases z : x=0
    · subst x
      have id : Q (A 0)=0 := by simp [A]
      rw [id]
      exact subset_closure MeasuredCone.SumCone.zero
    · have p : 0<e (Q (A x)) := pos x hx z
      have mem : MeasuredCone.SumCone S (G x) := .gen ⟨x,hx,rfl⟩
      have val : e (Q (A x)) • G x=Q (A x) := by simp [G,Function.update_of_ne z,F,smul_smul,p.ne']
      rw [←val]
      exact subset_closure (MeasuredCone.SumCone.scale _ p.le mem)
  obtain ⟨b,bn,bN,bR,bV,gp,m,budget,w,Y,active,d,dN,fit⟩ :=
    match_plan N V R S (kc.image_of_continuousOn cont) ⟨G 0,0,k0,rfl⟩ e lev etop ori gen
  choose y yK yval using (fun i=>(active i).2.1)
  let T := MeasuredCone.closedCone (Q '' R)
  let β := (N.liftQ (b:E→ₗ[ℝ]ℝ) (show N≤LinearMap.ker (b:E→ₗ[ℝ]ℝ) from bN)).toContinuousLinearMap
  have βQ (x : E) : β (Q x)=b x := rfl
  have βunit (p : E ⧸ N) : β p≤‖p‖ := by
    obtain ⟨x,rfl⟩ := N.mkQ_surjective p
    obtain ⟨h,hm,eq⟩ := minLift N x
    have score : b (x+h)=b x := by rw [map_add,bN h hm,add_zero]
    calc β (N.mkQ x) = b (x+h) := score.symm
         _ ≤ ‖x+h‖ := (le_abs_self _).trans ((b.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right bn (norm_nonneg (x+h))))
         _ = _ := eq
  have dual : ∀p∈T,0≤β p := MeasuredCone.cone_positive β (by rintro _ ⟨x,hx,rfl⟩;exact bR x hx)
  have rem : ∑i,w i • Q (Y i)∈T := by
    apply subset_closure
    have aux (s : Finset (Fin m)) : MeasuredCone.SumCone (Q '' R) (∑i∈s,w i • Q (Y i)) := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty]; exact .zero
      | @insert i s hi ih => rw [sum_insert hi];exact .add (.scale _ (active i).1.le (.gen ⟨Y i,(active i).2.1,rfl⟩)) ih
    exact aux univ
  have agree : infDist (-(Q V)) T=b V := by
    apply le_antisymm
    · apply (infDist_le_dist_of_mem rem).trans
      rw [dist_eq_norm,show -Q V-∑i,w i • Q (Y i) = -(Q V +∑i,w i • Q (Y i)) by abel,norm_neg]
      have d0 : Q d=0 := (Submodule.Quotient.mk_eq_zero N).mpr dN
      have qfit : Q (V+d+∑i,w i • Y i)=Q V+∑i,w i • Q (Y i) := by simp [map_sum,d0]
      rw [←qfit,←bV] at *
      exact (Submodule.Quotient.norm_mk_le N _).trans fit.le
    · apply (le_infDist ⟨_,rem⟩).mpr
      intro x hx
      rw [dist_eq_norm,show -Q V-x= -(Q V+x) by abel,norm_neg]
      have h := βunit (Q V+x)
      rw [map_add,βQ] at h
      linarith only [h,dual x hx]
  dsimp only
  rw [agree]
  refine ⟨b,bn,bN,fun x hx=>bR _ ⟨x,hx,rfl⟩,rfl,bV ▸ gp,m,budget,w,y,?_,d,dN,?_⟩
  · intro i;exact ⟨(active i).1,yK i,by change b (A (y i))=0;rw [yval i];exact (active i).2.2⟩
  · simpa only [←bV,←yval,A] using fit
end ClusterBanachSlice