import ClusterBanachTaylor
import ClusterRemoteTools
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Set MeasureTheory Metric
noncomputable section
namespace LocalRankBlind
abbrev E := ℝ×ℝ
def f (y : ℝ) : E := (y,y^2*(1-y^2))
def e₁ : E := (1,0)
def e₂ : E := (0,1)
def K := Icc (-(2:ℝ)) 2
def J (j : ℕ) := ClusterBanachTaylor.J f Set.univ j

theorem jets : J 1=e₁ ∧ J 2=e₂ ∧ LinearIndependent ℝ ![J 1,J 2] := by
  have d1 : deriv f=fun y=>(1,2*y-4*y^3) := by
    funext y
    have h : HasDerivAt (fun x : ℝ=>x^2*(1-x^2)) (2*y-4*y^3) y := by
      convert (hasDerivAt_pow 2 y).mul ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_pow 2 y)) using 1
      ring
    exact ((hasDerivAt_id y).prodMk h).deriv
  have d2 : HasDerivAt (fun y : ℝ=>((1:ℝ),2*y-4*y^3)) (0,2) 0 := by
    apply (hasDerivAt_const _ _).prodMk
    convert ((hasDerivAt_id (0:ℝ)).const_mul 2).sub ((hasDerivAt_pow 3 (0:ℝ)).const_mul 4) using 1
    norm_num
  have j1 : J 1=e₁ := by simp [J,ClusterBanachTaylor.J,iteratedDeriv_succ',d1,e₁]
  have j2 : J 2=e₂ := by
    unfold J ClusterBanachTaylor.J
    rw [iteratedDerivWithin_univ,show (2:ℕ)=1+1 by decide,iteratedDeriv_succ',iteratedDeriv_one,d1,d2.deriv]
    ext <;> norm_num [e₂,Nat.factorial]
  refine ⟨j1,j2,?_⟩
  rw [j1,j2,linearIndependent_fin2]
  constructor
  · intro bad
    have e := congrArg Prod.snd bad
    norm_num [e₂] at e
  · intro a bad
    have e := congrArg Prod.fst bad
    norm_num [e₁,e₂] at e

def N := Submodule.span ℝ ({e₁}:Set E)
local instance : IsClosed (N:Set E) := N.closed_of_finiteDimensional

theorem zero_gamma :
    infDist (-ClusterBanachPlan.P N (J 2))
      (MeasuredCone.closedCone ((ClusterBanachPlan.P N) '' ((fun x=>f x-f 0) '' K)))=0 := by
  let P := ClusterBanachPlan.P N
  have zero : P e₁=0 := (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span (mem_singleton _))
  have remote : f 2-f 0=(2:ℝ) • e₁+(-12:ℝ) • e₂ := by ext <;> norm_num [f,e₁,e₂]
  have gen : MeasuredCone.SumCone (P '' ((fun x=>f x-f 0) '' K)) (P (f 2-f 0)) :=
    .gen ⟨_,⟨2,by norm_num [K],rfl⟩,rfl⟩
  have ray := MeasuredCone.SumCone.scale (1/12) (by norm_num) gen
  rw [remote,map_add,map_smul,map_smul,zero,smul_zero,zero_add,smul_smul] at ray
  norm_num at ray
  apply infDist_zero_of_mem
  rw [jets.2.1]
  exact subset_closure ray

theorem no_global_witness : ¬∃b : E→L[ℝ] ℝ, b (J 1)=0 ∧ 0<b (J 2) ∧
    ∀y∈K,y≠0 → 0≤b (f y-f 0) := by
  rintro ⟨b,h1,h2,bd⟩
  rw [jets.1] at h1;rw [jets.2.1] at h2
  have id : f 2-f 0=(2:ℝ) • e₁+(-12:ℝ) • e₂ := by ext <;> norm_num [f,e₁,e₂]
  have bad := bd 2 (by norm_num [K]) (by norm_num)
  rw [id,map_add,map_smul,map_smul,h1,smul_zero,zero_add,smul_eq_mul] at bad
  linarith

def alternatives (h : ℝ) : Set E := {m | ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧
  (∀ᵐy ∂μ,y∈K) ∧ (1:ℝ)/4≤μ.real {h} ∧ m=∫y,f y ∂μ}

theorem invisible {h : ℝ} (hp : 0<h) (hs : h<1) :
    ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐy ∂μ,y∈K) ∧
      (1:ℝ)/4≤μ.real {h} ∧ (∫y,f y ∂μ)=f 0 ∧
      (∀g : ℝ→ℝ,(∫y,g y ∂μ)=
        (g h+g (-h))/4+(h^2*(1-h^2)/48)*(g 2+g (-2))+
          (1/2-2*(h^2*(1-h^2)/48))*g 0) ∧ infDist (f 0) (alternatives h)=0 := by
  let a := h^2*(1-h^2)/48
  have square : h^2≤1 := (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_pos hp];exact hs.le)
  have a0 : 0≤a := div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr square)) (by norm_num)
  have ab : a≤1/48 := by dsimp [a];have := sq_nonneg (h^2);nlinarith only [square,this]
  let w : Fin 5→ℝ := ![1/4,1/4,a,a,1/2-2*a]
  let y : Fin 5→ℝ := ![h,-h,2,-2,0]
  have ws : ∀i,0≤w i := by
    intro i
    fin_cases i <;> simp [w,a0]
    linarith
  have ss : (∑i,w i)=1 := by simp [w,Fin.sum_univ_succ];ring
  have loc : ∀i,y i∈K := by intro i;fin_cases i <;> simp [y,K] <;> constructor <;> linarith
  obtain ⟨μ,pm,sup,_,q,ints⟩ := ClusterRemoteTools.finiteLaw y w 0 ws ss (-2) (fun i=>(loc i).1)
  letI := pm
  have supp : ∀ᵐx ∂μ,x∈K := sup.mono (fun _ ⟨i,eq⟩=>eq ▸ loc i)
  have eval (g : ℝ→ℝ) : (∫x,g x ∂μ)=(g h+g (-h))/4+a*(g 2+g (-2))+(1/2-2*a)*g 0 := by
    rw [ints];simp [w,y,Fin.sum_univ_succ];ring
  have ig (g : ℝ→ℝ) (cg : Continuous g) : Integrable g μ := by
    obtain ⟨C,cb⟩ := isCompact_Icc.exists_bound_of_continuousOn cg.continuousOn (s:=K)
    exact (integrable_const C).mono' cg.aestronglyMeasurable (supp.mono cb)
  have target : (∫x,f x ∂μ)=f 0 := by
    unfold f
    rw [integral_pair (ig (fun x : ℝ=>x) continuous_id) (ig (fun x=>x^2*(1-x^2)) (by fun_prop)),eval,eval]
    ext <;> dsimp [a] <;> ring
  refine ⟨μ,pm,supp,q,target,eval,infDist_zero_of_mem ?_⟩
  exact ⟨μ,pm,supp,q,target.symm⟩

end LocalRankBlind
#print axioms LocalRankBlind.jets
#print axioms LocalRankBlind.zero_gamma
#print axioms LocalRankBlind.no_global_witness
#print axioms LocalRankBlind.invisible


