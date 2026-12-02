import ClusterBanachSlice
import KernelUpper

/-! Packing a true arbitrary-norm optimal static plan into the raw continuous
channel coordinates of the physical upper and lower recovery estimates. -/
open Set Finset Filter Metric ClusterBanachTaylor ClusterBanachPlan
open scoped Topology BigOperators
noncomputable section
namespace ClusterKernelPlan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance closedN (N : Submodule ℝ E) : IsClosed (N:Set E) := N.closed_of_finiteDimensional

def lowest (M : ℕ) (B : ℕ→E) := Submodule.span ℝ (Set.range (fun i : Fin (M-1)=>B (i.val+1)))
def gamma (M : ℕ) (B : ℕ→E) (Y : ℝ→E) (K : Set ℝ) :=
  let Q := P (lowest M B)
  infDist (-(Q (B M))) (MeasuredCone.closedCone (Q '' ((fun y=>Y y-Y 0) '' K)))

omit [FiniteDimensional ℝ E] in
theorem pack {M : ℕ} (Mp : 0<M) (B : ℕ→E) (d : E) (mem : d∈lowest M B) :
    ∃s : Fin (M+1)→ℝ,s 0=0 ∧ s (Fin.last M)=1 ∧ ∑j,s j • B j.val=B M+d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero Mp.ne'
  have dm : d∈Submodule.span ℝ (Set.range (fun i : Fin m=>B (i.val+1))) := by simpa [lowest] using mem
  obtain ⟨k,ke⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp dm
  let s : Fin ((m+1)+1)→ℝ := Fin.cons 0 (Fin.snoc k 1)
  refine ⟨s,rfl,?_,?_⟩
  · change s (Fin.last m).succ=1
    dsimp only [s];rw [Fin.cons_succ,Fin.snoc_last]
  · rw [Fin.sum_univ_succ]
    simp only [s,Fin.cons_zero,zero_smul,zero_add,Fin.cons_succ,Fin.val_succ]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.coe_castSucc,Fin.val_last,one_smul,ke]
    exact add_comm .. 

/-- The compact parameter and physical charts may differ outside the local
cluster. Equality of the raw compact curve with the closure of finite
observations supplies all endpoint approximants. -/
theorem design {r n : ℕ} (hr : 0<r) (f : Fin n→ℕ→ℝ→ℝ) (W : (Fin n→ℝ)≃L[ℝ] E)
    (F : ℝ→E) (K U D : Set ℝ) (kc : IsCompact K) (k0 : 0∈K)
    (ct : ContinuousOn F K) (cv : Convex ℝ U) (nh : U∈𝓝 (0:ℝ)) (reg : ContDiffOn ℝ (2*r) F U)
    (centre : F 0=W (KernelUpper.curve f 0))
    (jets : ∀j≤2*r,J F U j=W (fun k=>f k j 0/(j.factorial:ℝ)))
    (ind : LinearIndependent ℝ (fun j : Fin (2*r)=>J F U (j.val+1)))
    (images : closure (KernelUpper.curve f '' D)=W.symm '' (F '' K))
    (u : E→L[ℝ] ℝ) (low : ∀j,0<j → j<2*r → u (J F U j)=0)
    (top : 0<u (J F U (2*r))) (pos : ∀x∈K,x≠0 → 0<u (F x-F 0)) :
    let B := J F U
    let g := gamma (2*r) B F K
    ∃b : E→L[ℝ] ℝ,‖b‖≤1 ∧ (∀j,0<j→j<2*r→b (B j)=0) ∧
      (∀y∈D,0≤b (W (KernelUpper.curve f y)-W (KernelUpper.curve f 0))) ∧
      b (B (2*r))=g ∧ 0<g ∧ ∃m : ℕ,m≤n-2*r ∧
      ∃(s : Fin (2*r+1)→ℝ)(w : Fin m→ℝ)(v : Fin m→Fin n→ℝ),
        s 0=0 ∧ s (Fin.last (2*r))=1 ∧ (∀i,0<w i) ∧
        (∀H : ℝ,0<H → ∃y : Fin m→ℝ, (∀j,y j∈D) ∧ ∀j k, |f k 0 (y j)-v j k|≤H) ∧
        ‖W (KernelRemote.target f s w v)‖=g := by
  let B := J F U
  let M := 2*r
  let N := lowest M B
  have Mp : 0<M := by dsimp [M]; omega
  have mem (j : ℕ) (jp : 0<j) (jm : j<M) : B j∈N := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    exact Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩
  have zero : N≤LinearMap.ker (u:E→ₗ[ℝ]ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact low _ (by omega) (by have := j.isLt;dsimp [M] at *;omega)
  obtain ⟨b,bn,bN,bK,bV,gp,m,mc,w,y,good,d,dm,fit⟩ :=
    ClusterBanachSlice.compactPlan Mp F K U kc k0 ct cv nh reg N mem u zero top pos
  have il : LinearIndependent ℝ (fun j : Fin (M-1)=>B (j.val+1)) :=
    ind.comp (Fin.castLE (show M-1≤2*r by dsimp [M];omega)) (Fin.castLE_injective _)
  have ndim : Module.finrank ℝ N=M-1 := by simpa [N,lowest] using finrank_span_eq_card il
  have sz := N.finrank_quotient_add_finrank
  have eqdim : Module.finrank ℝ E=n := by simpa using W.toLinearEquiv.finrank_eq.symm
  obtain ⟨s,s0,sl,eqs⟩ := pack Mp B d dm
  let v := fun j=>W.symm (F (y j))
  have remote (H : ℝ) (hp : 0<H) : ∃q : Fin m→ℝ,(∀j,q j∈D) ∧ ∀j k,|f k 0 (q j)-v j k|≤H := by
    have each (j : Fin m) : ∃x∈D,dist (KernelUpper.curve f x) (v j)<H := by
      have member : v j∈closure (KernelUpper.curve f '' D) := by rw [images];exact ⟨_,⟨_,(good j).2.1,rfl⟩,rfl⟩
      obtain ⟨_,⟨x,xD,rfl⟩,close⟩ := Metric.mem_closure_iff.mp member H hp
      exact ⟨x,xD,by rwa [dist_comm]⟩
    choose q hq eq using each
    refine ⟨q,hq,fun j k=>?_⟩
    exact (show |f k 0 (q j)-v j k|≤‖KernelUpper.curve f (q j)-v j‖ by
      simpa only [Real.norm_eq_abs,Pi.sub_apply,KernelUpper.curve] using norm_le_pi_norm (KernelUpper.curve f (q j)-v j) k).trans
      (by simpa only [dist_eq_norm] using (eq j).le)
  have lift (j : Fin m) : W (v j)=F (y j) := W.apply_symm_apply _
  have wp : W (KernelRemote.target f s w v)=B M+d+∑i,w i • (F (y i)-F 0) := by
    rw [←eqs,centre]
    simp_rw [show ∀j : Fin (2*r+1), B j.val=W (fun k=>f k j.val 0/(j.val.factorial:ℝ)) from
        fun j=>jets _ (by have := j.isLt;omega),←lift,←map_sub,←map_smul,←map_sum,←map_add]
    apply congrArg W
    funext k
    simp only [KernelRemote.target,KernelLocal.jet,Pi.add_apply,sum_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,KernelUpper.curve]
    congr 1
    apply sum_congr rfl;intro j _;ring
  dsimp only
  refine ⟨b,bn,(fun j jp jm=>bN _ (mem _ jp jm)),?_,bV,gp,m,by omega,s,w,v,s0,sl,fun i=>(good i).1,
    remote,by rw [wp];exact fit⟩
  intro y yd
  have mem' : KernelUpper.curve f y∈W.symm '' (F '' K) := images ▸ subset_closure ⟨y,yd,rfl⟩
  obtain ⟨_,⟨z,zk,rfl⟩,val⟩ := mem'
  rw [←val,W.apply_symm_apply,←centre]
  exact bK _ zk

end ClusterKernelPlan