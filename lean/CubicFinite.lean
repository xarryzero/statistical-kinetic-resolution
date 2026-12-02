import CompactEscape
import CubicContact
import CubicClip

open Set Finset
open scoped InnerProductSpace BigOperators
noncomputable section
namespace CubicFinite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def curve (u v w : E) (y : ℝ) := y • u + y^2 • v + y^3 • w

def mix (T : ℝ→E) (lam h s : ℝ) := lam • T h+(1-lam) • T s

def dataHull (T : ℝ→E) (lam h L U : ℝ) := convexHull ℝ (mix T lam h '' Icc L U)

def branch (T : ℝ→E) (lam h l s : ℝ) :=
  let R := mix T lam h s
  let d := T l-T s
  R+CubicClip.weight R d (1-lam) • d

theorem collapse {m : ℕ} (a y : Fin m→ℝ) (A : ℝ→E) {l s : ℝ}
    (ww : ∀i,0≤a i) (ws : ∑i,a i=1) (sites : ∀i,y i=l ∨ y i=s) :
    ∃t∈Icc (0:ℝ) 1, ∑i,a i • A (y i)=A s+t • (A l-A s) := by
  classical
  let q := fun i => if y i=l then a i else 0
  have q0 (i) : 0≤q i := by dsimp [q];split <;> simp [ww]
  have qw (i) : q i≤a i := by dsimp [q];split <;> simp [ww]
  refine ⟨∑i,q i,⟨sum_nonneg (fun i _=>q0 i),(sum_le_sum (fun i _=>qw i)).trans_eq ws⟩,?_⟩
  have ent (i) : a i • A (y i)=a i • A s+q i • (A l-A s) := by
    by_cases el : y i=l
    · simp [q,el,smul_sub]
    · simp [q,el,(sites i).resolve_left el,show s≠l by simpa [(sites i).resolve_left el] using el]
  simp only [ent,sum_add_distrib,←sum_smul,ws,one_smul]

theorem inHull (T : ℝ→E) {lam h l s L U p : ℝ} (la : lam<1)
    (hl : l∈Icc L U) (hs : s∈Icc L U) (hp : p∈Icc 0 (1-lam)) :
    mix T lam h s+p • (T l-T s)∈dataHull T lam h L U := by
  let t := p/(1-lam)
  have M : 0<1-lam := sub_pos.mpr la
  have t0 : 0≤t := div_nonneg hp.1 M.le
  have t1 : t≤1 := (div_le_one M).mpr hp.2
  have tm : t*(1-lam)=p := div_mul_cancel₀ _ M.ne'
  have base (y : ℝ) (hy : y∈Icc L U) : mix T lam h y∈dataHull T lam h L U :=
    subset_convexHull ℝ _ ⟨y,hy,rfl⟩
  have hc := (convex_convexHull ℝ _ ) (base s hs) (base l hl) (sub_nonneg.mpr t1) t0
    (show (1-t)+t=1 by ring)
  have id : (1-t) • mix T lam h s+t • mix T lam h l=mix T lam h s+p • (T l-T s) := by
    rw [sub_smul,one_smul,←tm]
    unfold mix
    simp only [smul_add,smul_sub,smul_smul]
    abel
  rwa [id] at hc

variable [FiniteDimensional ℝ E]

/-- The compact cubic optimization is one of two endpoint sheets, each with an
explicitly clipped optimal mass. The proof starts at the full moment hull. -/
theorem exact (u v w : E) (second : E→ₗ[ℝ]ℝ)
    (su : second u=0) (sv : second v=1) (sw : second w=0)
    {lam h L U : ℝ} (lp : 0<lam) (lt1 : lam<1) (hn : h≠0) (lu : L<U) :
    let T := curve u v w
    let H := dataHull T lam h L U
    ∃l∈({L,U}:Set ℝ),∃s∈Icc L U,
      branch T lam h l s∈H ∧ ∀x∈H,‖branch T lam h l s‖^2≤‖x‖^2 := by
  classical
  let T := curve u v w
  let R := mix T lam h
  let K := R '' Icc L U
  let H := convexHull ℝ K
  change ∃l∈({L,U}:Set ℝ),∃s∈Icc L U,branch T lam h l s∈H ∧ _
  have tn : Continuous T := by unfold T curve;fun_prop
  have rn : Continuous R := continuous_const.add (tn.const_smul _)
  have kc : IsCompact K := isCompact_Icc.image rn
  have non : H.Nonempty := ⟨R L,subset_convexHull ℝ K ⟨L,⟨le_rfl,lu.le⟩,rfl⟩⟩
  have cv : Convex ℝ H := convex_convexHull ℝ K
  obtain ⟨z,hz,opt⟩ := exists_norm_eq_iInf_of_complete_convex non
    (CompactEscape.compact_hull kc).isClosed.isComplete cv (0:E)
  have sup := (norm_eq_iInf_iff_real_inner_le_zero cv hz).mp opt
  have vari (x : E) (hx : x∈H) : ⟪z,z⟫_ℝ ≤ ⟪z,x⟫_ℝ := by
    have e := sup x hx
    simpa [inner_sub_right,sub_nonpos] using e
  have least (x : E) (hx : x∈H) : ‖z‖≤‖x‖ := by
    have hh := opt.trans_le (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _=>norm_nonneg _)⟩ (⟨x,hx⟩ : H))
    simpa using hh
  obtain ⟨m,_,a,Y,ap,Ys,ws,mean⟩ := CompactEscape.hull_representation hz
  choose y ys yv using Ys
  have raw : ∑i,a i • R (y i)=z := by simpa only [yv] using mean
  have ss (y : ℝ) : second (T y)=y^2 := by simp [T,curve,su,sv,sw]
  have sec (y : ℝ) : second (R y)=lam*h^2+(1-lam)*y^2 := by simp [R,mix,ss]
  have sn : 0<second z := by
    rw [←raw,map_sum]
    simp only [map_smul,smul_eq_mul,sec,mul_add,sum_add_distrib,←sum_mul,ws,one_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos lp (sq_pos_of_ne_zero hn))
      (sum_nonneg (fun i _=>mul_nonneg (ap i).le (mul_nonneg (sub_nonneg.mpr lt1.le) (sq_nonneg _))))
  have zn : z≠0 := fun e=>by simp [e] at sn
  let A := ⟪z,u⟫_ℝ
  let B := ⟪z,v⟫_ℝ
  let C := ⟪z,w⟫_ℝ
  have valT (y : ℝ) : ⟪z,T y⟫_ℝ=CubicContact.poly A B C y := by
    simp [T,curve,CubicContact.poly,A,B,C,inner_add_right,real_inner_smul_right,mul_comm]
  have valR (y : ℝ) : ⟪z,R y⟫_ℝ=lam*⟪z,T h⟫_ℝ+(1-lam)*CubicContact.poly A B C y := by
    simp only [R,mix,inner_add_right,real_inner_smul_right,valT]
  have weighted : ∑i,a i*⟪z,R (y i)⟫_ℝ=⟪z,z⟫_ℝ := by
    calc
      _ = ⟪z,∑i,a i • R (y i)⟫_ℝ := by simp only [inner_sum,real_inner_smul_right]
      _ = _ := by rw [raw]
  have abc : A≠0 ∨ B≠0 ∨ C≠0 := by
    by_cases a0 : A=0
    case neg => exact Or.inl a0
    by_cases b0 : B=0
    case neg => exact Or.inr (Or.inl b0)
    by_cases c0 : C=0
    case neg => exact Or.inr (Or.inr c0)
    exfalso
    have H0 : ∀y,⟪z,R y⟫_ℝ=0 := by intro t; simp [valR,valT,CubicContact.poly,a0,b0,c0]
    simp only [H0,mul_zero,sum_const_zero] at weighted
    exact (real_inner_self_pos.mpr zn).ne' weighted.symm
  have each (y : ℝ) (hy : y∈Icc L U) := vari (R y) (subset_convexHull ℝ K ⟨y,hy,rfl⟩)
  have sumz : ∑i,a i*(⟪z,R (y i)⟫_ℝ-⟪z,z⟫_ℝ)=0 := by
    simp only [mul_sub,sum_sub_distrib,weighted,←sum_mul,ws,one_mul,sub_self]
  have contact (i) : ⟪z,R (y i)⟫_ℝ=⟪z,z⟫_ℝ := by
    have a0 := (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (ap j).le (sub_nonneg.mpr (each _ (ys j))))).mp sumz i (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp a0).resolve_left (ap i).ne')
  obtain ⟨l,hl,s,hs,sites⟩ := CubicContact.sites lu abc
  have yc (i) : y i=l ∨ y i=s := by
    apply sites _ (ys i)
    intro k hk
    have e := (contact i).le.trans (each _ hk)
    rw [valR,valR] at e
    exact le_of_mul_le_mul_left (le_of_add_le_add_left e) (sub_pos.mpr lt1)
  obtain ⟨t,ht,eq⟩ := collapse a y R (fun i=>(ap i).le) ws yc
  let p := t*(1-lam)
  have M : 0≤1-lam := sub_nonneg.mpr lt1.le
  have hp : p∈Icc 0 (1-lam) := ⟨mul_nonneg ht.1 M, mul_le_of_le_one_left M ht.2⟩
  have eqz : R s+p • (T l-T s)=z := by
    rw [←raw,eq]
    dsimp only [R,mix,p]
    simp only [smul_sub,add_sub_add_left_eq_sub,smul_smul]
  have el : l∈Icc L U := by rcases hl with e|e <;> rcases e with rfl <;> exact ⟨by simp [lu.le],by simp [lu.le]⟩
  have clip := CubicClip.exact (R s) (T l-T s) (1-lam) M
  refine ⟨l,hl,s,hs,inHull T lt1 el hs clip.1,?_⟩
  intro x hx
  exact ((clip.2 p hp).trans_eq (congrArg (fun q : E=>‖q‖^2) eqz)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (least _ hx) 2)

end CubicFinite
#print axioms CubicFinite.exact


