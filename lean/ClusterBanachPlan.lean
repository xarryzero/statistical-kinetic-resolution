import CompactEscape
import Mathlib.Analysis.Normed.Group.Quotient

/-! The quotient geometry and finite remote recovery plan for a finite
dimensional data space with any norm, without any Hilbert identification. -/
open Set Metric
open scoped BigOperators
noncomputable section
namespace ClusterBanachPlan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance closedN (N : Submodule ℝ E) : IsClosed (N:Set E) := N.closed_of_finiteDimensional

def P (N : Submodule ℝ E) : E →L[ℝ] (E ⧸ N) := LinearMap.toContinuousLinearMap N.mkQ

theorem minLift (N : Submodule ℝ E) (x : E) : ∃d∈N, ‖x+d‖=‖P N x‖ := by
  obtain ⟨y,hy,eq⟩ := N.closed_of_finiteDimensional.exists_infDist_eq_dist
    (show (N:Set E).Nonempty from ⟨0,N.zero_mem⟩) x
  refine ⟨-y,N.neg_mem hy,?_⟩
  change ‖x + -y‖=‖(Submodule.Quotient.mk x : E ⧸ N)‖
  rw [show ‖(Submodule.Quotient.mk x : E ⧸ N)‖=infDist x (N:Set E) from
    QuotientAddGroup.norm_mk (S:=N.toAddSubgroup) x,eq,dist_eq_norm,sub_eq_add_neg]

theorem match_plan (N : Submodule ℝ E) (V : E) (R : Set E) (S : Set (E ⧸ N))
    (hs : IsCompact S) (hn : S.Nonempty) (e : (E ⧸ N)→L[ℝ] ℝ) (lev : ∀x∈S,e x=1)
    (top : 0<e (P N V))
    (ori : ∀x∈S, (∃d : ℝ,0<d ∧ x=d • P N V) ∨ ∃y∈R,∃d : ℝ,0<d ∧ x=d • P N y)
    (gen : ∀y∈R,P N y∈MeasuredCone.closedCone S) :
    let T := MeasuredCone.closedCone S
    let γ := infDist (-(P N V)) T
    ∃b : E→L[ℝ] ℝ, ‖b‖≤1 ∧ (∀x∈N,b x=0) ∧ (∀x∈R,0≤b x) ∧ b V=γ ∧ 0<γ ∧
      ∃m : ℕ,m+1≤Module.finrank ℝ (E ⧸ N) ∧ ∃w : Fin m→ℝ,∃y : Fin m→E,
        (∀i,0<w i ∧ y i∈R ∧ b (y i)=0) ∧ ∃d∈N, ‖V+d+∑i,w i • y i‖=γ := by
  let Q := P N
  let T := MeasuredCone.closedCone S
  let v := Q V
  have nonneg : ∀x∈T,0≤e x := MeasuredCone.cone_positive e (fun x hx=>(lev x hx).ge.trans' zero_le_one)
  have out : -v∉T := by intro h; have z := nonneg _ h;rw [map_neg] at z;change 0<e v at top;linarith
  have co : Convex ℝ {x | MeasuredCone.SumCone S x} := by
    intro x hx y hy a b ha hb _; exact .add (.scale a ha hx) (.scale b hb hy)
  have sc (s : ℝ) (h : 0≤s) (x : E ⧸ N) (hx : x∈T) : s • x∈T :=
    map_mem_closure (continuous_id'.const_smul s) hx (fun _ hh=>MeasuredCone.SumCone.scale s h hh)
  obtain ⟨t,B,ht,hd,he,hB,hv,hBt,hT⟩ := NormConeDual.attained isClosed_closure co.closure
    (subset_closure (MeasuredCone.SumCone.zero : MeasuredCone.SumCone S 0)) sc v out
  let b := B.comp Q
  have bn : ‖b‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    calc ‖b x‖ ≤ ‖Q x‖ := by simpa [b,hB] using B.le_opNorm (Q x)
         _ ≤ 1*‖x‖ := by simpa using Submodule.Quotient.norm_mk_le N x
  have ker (x : E) (hx : x∈N) : b x=0 := by
    have h : Q x=0 := (Submodule.Quotient.mk_eq_zero N).mpr hx
    change B (Q x)=0; rw [h,map_zero]
  have Bn : (B : (E ⧸ N) →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h;have t := LinearMap.congr_fun h v;change B v=0 at t;linarith
  have dim : 0<Module.finrank ℝ (E ⧸ N) := by have := Module.Dual.finrank_ker_add_one_of_ne_zero Bn;omega
  refine ⟨b,bn,ker,fun x hx=>hT _ (gen x hx),hv,hd,?_⟩
  have lift {m : ℕ} {w : Fin m→ℝ} {y : Fin m→E} (sum : ∑i,w i • Q (y i)=t) :
      ∃d∈N,‖V+d+∑i,w i • y i‖=infDist (-v) T := by
    obtain ⟨d,dm,id⟩ := minLift N (V+∑i,w i • y i)
    have eqp : Q (V+∑i,w i • y i)=v+t := by simp [v,map_sum,map_smul,sum]
    refine ⟨d,dm,?_⟩
    rw [show V+d+∑i,w i • y i=V+∑i,w i • y i+d by abel,id]
    change ‖Q (V+∑i,w i • y i)‖=_
    rw [eqp];exact he
  rcases CompactEscape.sharp_contacts S hs hn e B lev
    (fun x hx => hT _ (subset_closure (MeasuredCone.SumCone.gen hx))) Bn ht hBt with zero|cfg
  · refine ⟨0,dim,Fin.elim0,Fin.elim0,(fun i=>Fin.elim0 i),?_⟩
    apply lift; simp [zero]
  · obtain ⟨m,hm,w,x,wp,hx,eqn⟩ := cfg
    have loc (i : Fin m) : ∃ y ∈ R, ∃ h : ℝ, 0<h ∧ x i=h • Q y := by
      rcases ori _ (hx i).1 with ⟨d,dp,de⟩|remote
      · have zz := (hx i).2
        rw [de,map_smul,smul_eq_mul] at zz
        change d*B v=0 at zz
        have pos : 0<B v := by linarith
        exact False.elim ((mul_pos dp pos).ne' zz)
      · exact remote
    choose y yh c cp eqy using loc
    refine ⟨m,hm,fun i=>w i*c i,y,?_,?_⟩
    · intro i
      have hh := (hx i).2
      rw [eqy,map_smul,smul_eq_mul] at hh
      exact ⟨mul_pos (wp _) (cp _),yh _,(mul_eq_zero.mp hh).resolve_left (cp _).ne'⟩
    · apply lift; simpa only [mul_smul,←eqy] using eqn
end ClusterBanachPlan