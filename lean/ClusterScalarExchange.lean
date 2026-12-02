import ClusterScalarMenu
open Finset Set Polynomial
open scoped BigOperators
noncomputable section
namespace ClusterScalarExchange
open ClusterScalarAllocation ClusterScalarMenu
variable {I : Type*} [Fintype I] [DecidableEq I]

def replaced (a v : I→ℝ) (j : I) (r : ℝ) (i : I) :=
  a i-r*v i+(if i=j then r else 0)

theorem exchange [Nonempty I] (a v : I→ℝ) (nz : ∀i,a i≠0)
    (bad : 1 < abs (∑i,v i*axis (a i))) :
    ∃j : I, ∃r : ℝ, r*v j=a j ∧ (∑i,|replaced a v j r i|)<∑i,|a i| := by
  classical
  let g := ∑i,v i*axis (a i)
  let e := axis g
  have gn : g≠0 := by intro h;change 1 < abs g at bad;rw [h,abs_zero] at bad;linarith
  have es : e^2=1 := (signs gn).2.2
  have ae : |e|=1 := by dsimp [e,axis];split <;> norm_num
  let W := fun i=>e*v i/a i
  have val (i) : |a i| *W i=e*(v i*axis (a i)) := by
    have h := (signs (nz i)).1
    rw [←h];dsimp [W];field_simp [nz];ring
  have tot : (∑i,|a i| *W i)=|g| := by
    simp only [val,←mul_sum];rw [mul_comm];exact (signs gn).1
  obtain ⟨j,_,mx⟩:=univ.exists_max_image W univ_nonempty
  have wp : 0<W j := by
    by_contra! h
    have k : (∑i,|a i| *W i)≤0 :=sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ((mx i (mem_univ _)).trans h))
    rw [tot] at k;linarith only [k,bad]
  let r := e/W j
  let B := fun i=>a i-r*v i
  have factor (i) : B i=a i*(1-W i/W j) := by
    dsimp [B,r,W];field_simp [nz i,nz j,(show e*v j≠0 from by
      intro h;have h':W j=0 := by dsimp [W];rw [h,zero_div]
      exact wp.ne' h')];ring
  have bj : B j=0 := by rw [factor,div_self wp.ne',sub_self,mul_zero]
  have st (i) : |B i|=|a i| *(1-W i/W j) := by
    rw [factor,abs_mul,abs_of_nonneg (sub_nonneg.mpr ((div_le_one wp).mpr (mx i (mem_univ _))))]
  have ar : |r|=(W j)⁻¹ := by simp [r,abs_div,ae,abs_of_pos wp]
  have terms (i) : |replaced a v j r i| = |B i|+(if i=j then |r| else 0) := by
    by_cases h : i=j
    · subst i;change |B _+ _|=_;simp [bj]
    · simp [replaced,B,h]
  have total : (∑i,|replaced a v j r i|)=(∑i,|a i|)-|g|/W j+(W j)⁻¹ := by
    simp only [terms,sum_add_distrib,sum_ite_eq',mem_univ,if_true,ar,st,mul_sub,mul_one,mul_div_assoc',sum_sub_distrib,←sum_div,tot]
    simp
  refine ⟨j,r,by change a j-r*v j=0 at bj;linarith only [bj],?_⟩
  rw [total]
  have less : (W j)⁻¹ < |g|/W j := by
    rw [←one_div];exact (div_lt_div_iff_of_pos_right wp).mpr bad
  linarith only [less]

end ClusterScalarExchange
