import EndpointAperture
import Mathlib.Analysis.InnerProductSpace.Projection

open scoped InnerProductSpace
open Set ConeBudget EndpointAperture
noncomputable section
namespace EndpointSecant
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_mul {x : E} (hx : x≠0) : ‖x‖ • unit x=x := by
  rw [unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem contraction {A : E→ₗ[ℝ] E} {e : ℝ} (he : 0≤e) (ha : MetricBounds A (-e) e)
    (x : E) : ‖A x‖≤e*‖x‖ := by
  by_cases h : x=0
  · simp [h]
  let u:=unit x
  have hu : ‖u‖=1 := unit_norm h
  have unit_bound : ‖A u‖≤e := by
    by_cases z : A u=0
    · simpa [z] using he
    let v:=unit (A u)
    have hv : ‖v‖=1 := unit_norm z
    have xy : form A v u=‖A u‖ := by
      rw [form];change ⟪((‖A u‖)⁻¹:ℝ) • A u,A u⟫_ℝ=_
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr z),one_mul]
    have P := (ha.bounds (u+v)).2
    have N := (ha.bounds (u-v)).1
    have sym := ha.symm u v
    unfold energy form at P N xy sym
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_self_eq_norm_sq,hu,hv,real_inner_comm v u] at P N
    nlinarith
  have r : A x=‖x‖ • A u := by rw [←map_smul,unit_mul h]
  rw [r,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left unit_bound (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem metric_turn {G : E→ₗ[ℝ] E} {m M : ℝ} (hm : 0<m) (hM : m≤M) (H : MetricBounds G m M)
    (x : E) : ‖x-(2/(M+m)) • G x‖≤((M-m)/(M+m))*‖x‖ := by
  let a:=2/(M+m)
  let e:=(M-m)/(M+m)
  let A : E→ₗ[ℝ] E := LinearMap.id - a • G
  have d : 0<M+m := by linarith
  have ap : 0≤a := div_nonneg (by norm_num) d.le
  have eq (y z : E) : form A y z=⟪y,z⟫_ℝ-a*form G y z := by
    change ⟪y,z - a • G z⟫_ℝ=_;rw [inner_sub_right,real_inner_smul_right];rfl
  have left : 1-a*M = -e := by dsimp [a,e];field_simp;ring
  have right : 1-a*m=e := by dsimp [a,e];field_simp;ring
  apply contraction (A:=A) (div_nonneg (sub_nonneg.mpr hM) d.le)
  constructor
  · intro y z;rw [eq,eq,H.symm y z,real_inner_comm y z]
  · intro y;rw [energy,eq];change -e*⟪y,y⟫_ℝ≤⟪y,y⟫_ℝ-a*energy G y ∧ ⟪y,y⟫_ℝ-a*energy G y≤e*⟪y,y⟫_ℝ
    rw [←left,←right]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (H.bounds y).2 ap]
    · linarith only [mul_le_mul_of_nonneg_left (H.bounds y).1 ap]

def costs (F : Set E) (R : E) : Set ℝ := {k | ∃G : E→ₗ[ℝ] E,∃m M : ℝ,
    0<m ∧ m≤M ∧ MetricBounds G m M ∧ G R∈F ∧ k=M/m}

theorem realize {R p : E} (hR : R≠0) (hp : p≠0) (orth : ⟪R-p,p⟫_ℝ=0) :
    let s:=‖R-p‖/‖R‖
    ∃G : E→ₗ[ℝ] E,MetricBounds G (1-s) (1+s) ∧ G R=p := by
  dsimp only
  by_cases same : R=p
  · subst p; refine ⟨stretch 1 0 (0:E),?_,?_⟩
    · simpa using (stretch_admissible (m:=1) (M:=1) (a:=0) (e:=(0:E)) (by norm_num) (by simp))
    · simp [stretch]
  let D:=R-p
  let u:=unit R
  let v:=unit D
  let s:=‖D‖/‖R‖
  have d0 : D≠0 := sub_ne_zero.mpr same
  have Ru : ‖u‖=1 := unit_norm hR
  have Dv : ‖v‖=1 := unit_norm d0
  have s0 : 0<s := div_pos (norm_pos_iff.mpr d0) (norm_pos_iff.mpr hR)
  have ph : ⟪p,D⟫_ℝ=0 := (real_inner_comm _ _).trans orth
  have RD : ⟪R,D⟫_ℝ=‖D‖^2 := by
    rw [show R=D+p by dsimp [D];abel,inner_add_left,real_inner_self_eq_norm_sq,ph,add_zero]
  have c : ⟪u,v⟫_ℝ=s := by
    change ⟪(‖R‖⁻¹:ℝ) • R,(‖D‖⁻¹:ℝ) • D⟫_ℝ=_
    rw [real_inner_smul_left,real_inner_smul_right,RD];dsimp [s];field_simp [norm_ne_zero_iff.mpr hR,norm_ne_zero_iff.mpr d0];ring
  have PY : ‖R‖^2=‖D‖^2+‖p‖^2 := by
    calc
      _ = ‖D+p‖^2 := congrArg (fun z : E=>‖z‖^2) (by dsimp [D];abel)
      _ = _ := by rw [norm_add_sq_real,orth];ring
  have small : s<1 := (div_lt_one (norm_pos_iff.mpr hR)).2 (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hp),norm_nonneg R])
  have bound := (stretch_pair (m:=1-s) (M:=1+s) (by linarith) Ru Dv c small).1
  let G:=stretch (1-s) (((1+s)-(1-s))/(2*(1-s))) (u-v)
  have uv : ⟪u-v,u⟫_ℝ=1-s := by rw [inner_sub_left,real_inner_self_eq_norm_sq,Ru,show ⟪v,u⟫_ℝ=s from (real_inner_comm _ _).trans c];ring
  have Gu : G u=u-s • v := by
    change (1-s) • u+((((1+s)-(1-s))/(2*(1-s)))*⟪u-v,u⟫_ℝ) • (u-v)=_
    rw [uv,show (((1+s)-(1-s))/(2*(1-s)))*(1-s)=s by field_simp [(sub_pos.mpr small).ne'];ring]
    module
  refine ⟨G,bound,?_⟩
  calc
    G R=‖R‖ • G u := by rw [←map_smul,unit_mul hR]
    _=p := by rw [Gu,smul_sub,unit_mul hR,smul_smul,show ‖R‖*s=‖D‖ by dsimp [s];field_simp [norm_ne_zero_iff.mpr hR],unit_mul d0];dsimp [D];abel


/-- Exact condition-number optimization over the whole projected dual face. -/
theorem optimal {F : Set E} (cv : Convex ℝ F) (zero : (0:E)∈F)
    (scale : ∀a:ℝ,0≤a → ∀y∈F,a • y∈F) {R p : E} (hR : R≠0) (mem : p∈F)
    (near : ‖R-p‖=⨅y:F,‖R-y.val‖) :
    (p=0 → costs F R=∅) ∧ (p≠0 →
      let s:=Real.sqrt (1-‖p‖^2/‖R‖^2)
      IsLeast (costs F R) ((1+s)/(1-s))) := by
  have normal:=(norm_eq_iInf_iff_real_inner_le_zero cv mem).mp near
  have q0:=normal _ zero
  have q2:=normal _ (scale 2 (by norm_num) p mem)
  rw [zero_sub,inner_neg_right] at q0
  rw [two_smul,add_sub_cancel_right] at q2
  have orth : ⟪R-p,p⟫_ℝ=0 := by linarith
  have nr : 0<‖R‖ := norm_pos_iff.mpr hR
  constructor
  · intro p0; apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨G,m,M,m0,_,hG,GF,rfl⟩
    have H := normal _ GF
    simp only [p0,sub_zero] at H
    have H':= (hG.bounds R).1
    rw [energy,form,real_inner_self_eq_norm_sq] at H'
    exact (not_lt_of_ge H) ((mul_pos m0 (sq_pos_of_pos nr)).trans_le H')
  · intro pn
    let s:=‖R-p‖/‖R‖
    have P : ‖R‖^2=‖R-p‖^2+‖p‖^2 := by
      calc
        _ = ‖(R-p)+p‖^2 := by rw [sub_add_cancel]
        _ = _ := by rw [norm_add_sq_real,orth];ring
    have small : s<1 := (div_lt_one nr).mpr (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr pn)])
    have s0 : 0≤s := div_nonneg (norm_nonneg _) nr.le
    have re : Real.sqrt (1-‖p‖^2/‖R‖^2)=s := by
      apply (Real.sqrt_eq_iff_eq_sq (x:=1-‖p‖^2/‖R‖^2) (y:=s) _ s0).mpr
      · dsimp [s];field_simp [nr.ne'];linarith
      · rw [sub_nonneg,div_le_one (sq_pos_of_pos nr)];nlinarith [sq_nonneg ‖R-p‖]
    dsimp only;rw [re]
    constructor
    · obtain ⟨G,hG,he⟩:=realize hR pn orth
      exact ⟨G,1-s,1+s,sub_pos.mpr small,by linarith,hG,he ▸ mem,rfl⟩
    · rintro _ ⟨G,m,M,m0,mM,hG,GF,rfl⟩
      have den : 0<M+m := by linarith
      have y : (2/(M+m)) • G R∈F := scale _ (div_nonneg (by norm_num) den.le) _ GF
      have near' : ‖R-p‖≤‖R-(2/(M+m)) • G R‖ := near.le.trans (ciInf_le
        ⟨0,by rintro _ ⟨i,rfl⟩;exact norm_nonneg _⟩ (⟨_,y⟩:F))
      have sBound : s≤(M-m)/(M+m) := (div_le_iff₀ nr).mpr (near'.trans (metric_turn m0 mM hG R))
      have b:=(le_div_iff₀ den).mp sBound
      apply (div_le_div_iff₀ (sub_pos.mpr small) m0).mpr
      linarith

def face (T : Set E) (t : E) : Set E := {b | (∀x∈T,0≤⟪x,b⟫_ℝ) ∧ ⟪t,b⟫_ℝ=0}

theorem face_geometry (T : Set E) (t : E) :
    IsClosed (face T t) ∧ Convex ℝ (face T t) ∧ (0:E)∈face T t ∧
    ∀a:ℝ,0≤a → ∀b∈face T t,a • b∈face T t := by
  have eq : face T t=(⋂x∈T,{b : E|0≤⟪x,b⟫_ℝ})∩{b : E|⟪t,b⟫_ℝ=0} := by ext;simp [face]
  refine ⟨?_,?_,by simp [face],?_⟩
  · rw [eq];exact (isClosed_iInter (fun x => isClosed_iInter (fun _ => isClosed_le continuous_const
      (continuous_const.inner continuous_id)))).inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  · intro x hx y hy a b pa pb _;constructor
    · intro z hz;rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact add_nonneg (mul_nonneg pa (hx.1 _ hz)) (mul_nonneg pb (hy.1 _ hz))
    · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx.2,hy.2];ring
  · intro a ha v hv;constructor
    · intro x hx;rw [real_inner_smul_right];exact mul_nonneg ha (hv.1 _ hx)
    · rw [real_inner_smul_right,hv.2,mul_zero]

theorem on_face [CompleteSpace E] (T : Set E) (t R : E) (hR : R≠0) :
    ∃p∈face T t, ‖R-p‖=⨅y:face T t,‖R-y.val‖ ∧
      (p=0 → costs (face T t) R=∅) ∧ (p≠0 →
      let s:=Real.sqrt (1-‖p‖^2/‖R‖^2)
      IsLeast (costs (face T t) R) ((1+s)/(1-s))) := by
  obtain ⟨cl,cv,z,scale⟩:=face_geometry T t
  obtain ⟨p,hp,eq⟩:=exists_norm_eq_iInf_of_complete_convex ⟨0,z⟩ cl.isComplete cv R
  exact ⟨p,hp,eq,optimal cv z scale hR hp eq⟩

theorem first_order {c q : ℝ} (h : ∀s∈Icc (0:ℝ) 1,0≤2*s*c+s^2*q) : 0≤c := by
  by_contra! hc
  let d:=1+|q|-c
  have dp : 0<d := by dsimp [d];linarith [abs_nonneg q]
  let s:=-c/d
  have sp : 0<s := div_pos (neg_pos.mpr hc) dp
  have s1 : s≤1 := (div_le_one dp).mpr (by dsimp [d];linarith [abs_nonneg q])
  have h' := h s ⟨sp.le,s1⟩
  have sq : s*q≤ -c := by
    have qd : q≤d := by dsimp [d];linarith [le_abs_self q]
    exact (mul_le_mul_of_nonneg_left qd sp.le).trans_eq (div_mul_cancel₀ _ dp.ne')
  nlinarith [mul_le_mul_of_nonneg_left sq sp.le,mul_neg_of_pos_of_neg sp hc]

theorem optimum_iff {T : Set E} (cv : Convex ℝ T) (z : (0:E)∈T)
    (twice : ∀t∈T,(2:ℝ) • t∈T) {v t : E} (ht : t∈T)
    {G : E→ₗ[ℝ] E} {m M : ℝ} (hm : 0<m) (H : MetricBounds G m M) :
    (∀y∈T,energy G (v+t)≤energy G (v+y)) ↔ G (v+t)∈face T t := by
  let R:=v+t
  have expansion (D : E) (s : ℝ) : energy G (R+s • D) =
    energy G R+2*s*form G D R+s^2*energy G D := by
    have h:=energy_span G H R D 1 s
    rw [one_smul,H.symm R D] at h
    rw [h];unfold BudgetDistortion.plane;ring
  constructor
  · intro opt
    have normal (y : E) (hy : y∈T) : 0≤form G (y-t) R := by
      apply first_order (q:=energy G (y-t))
      intro s hs
      have h:=opt _ (cv ht hy (sub_nonneg.mpr hs.2) hs.1 (by ring : 1-s+s=1))
      have eq : v+((1-s) • t+s • y)=R+s • (y-t) := by dsimp [R];module
      rw [eq,expansion] at h
      change energy G R≤_ at h;linarith
    have A:=normal _ z
    have B:=normal _ (twice t ht)
    rw [two_smul,add_sub_cancel_right] at B
    rw [zero_sub,form,inner_neg_left] at A
    have eq : form G t R=0 := le_antisymm (by unfold form;linarith) B
    refine ⟨?_,eq⟩
    intro y hy
    have e:=normal y hy;rw [form,inner_sub_left] at e
    exact sub_nonneg.mp e |>.trans' eq.ge
  · intro hf y hy
    have q0 : 0≤energy G (y-t) := (mul_nonneg hm.le real_inner_self_nonneg).trans (H.bounds _).1
    have D : 0≤form G (y-t) R := by rw [form,inner_sub_left,hf.2,sub_zero];exact hf.1 _ hy
    have eq : v+y=R+(1:ℝ) • (y-t) := by dsimp [R];rw [one_smul];abel
    rw [eq,expansion];change energy G R≤_;nlinarith

def correctionCosts (T : Set E) (v t : E) : Set ℝ := {k | ∃G : E→ₗ[ℝ] E,∃m M : ℝ,
    0<m ∧ m≤M ∧ MetricBounds G m M ∧ (∀y∈T,energy G (v+t)≤energy G (v+y)) ∧ k=M/m}

theorem minimum_condition [CompleteSpace E] {T : Set E} (cv : Convex ℝ T) (z : (0:E)∈T)
    (twice : ∀t∈T,(2:ℝ) • t∈T) {v t : E} (ht : t∈T) (hR : v+t≠0) :
    ∃p∈face T t, ‖v+t-p‖=⨅y:face T t,‖v+t-y.val‖ ∧
      (p=0 → correctionCosts T v t=∅) ∧ (p≠0 →
      let s:=Real.sqrt (1-‖p‖^2/‖v+t‖^2)
      IsLeast (correctionCosts T v t) ((1+s)/(1-s))) := by
  have eq : correctionCosts T v t=costs (face T t) (v+t) := by
    ext k
    constructor <;> rintro ⟨G,m,M,hm,hM,H,hh,e⟩
    · exact ⟨G,m,M,hm,hM,H,(optimum_iff cv z twice ht hm H).mp hh,e⟩
    · exact ⟨G,m,M,hm,hM,H,(optimum_iff cv z twice ht hm H).mpr hh,e⟩
  simpa only [eq] using on_face T t (v+t) hR
end EndpointSecant

