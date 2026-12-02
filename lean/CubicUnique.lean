import CubicIdent
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace
noncomputable section
namespace CubicUnique
open CubicFinite CubicIdent CubicLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem normals {H : Set E} (cv : Convex ℝ H) {z : E} (hz : z∈H) (opt : ‖z‖=infDist 0 H) :
    (∀x∈H,⟪z,z⟫_ℝ≤⟪z,x⟫_ℝ) ∧ ∀x∈H,‖x‖=‖z‖ → x=z := by
  have he : ‖(0:E)-z‖=⨅x : H,‖(0:E)-(x:E)‖ := by
    simp only [zero_sub,norm_neg]
    simpa [infDist_eq_iInf,dist_zero_left] using opt
  have hres := (norm_eq_iInf_iff_real_inner_le_zero cv hz).mp he
  have vari (x : E) (hx : x∈H) : ⟪z,z⟫_ℝ≤⟪z,x⟫_ℝ := by simpa [inner_sub_right,sub_nonpos] using hres x hx
  refine ⟨vari,?_⟩
  intro x hx eqn
  have h := vari x hx
  rw [←sub_eq_zero,←inner_self_eq_zero (𝕜:=ℝ)]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x z,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,eqn]
  rw [real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm] at h
  nlinarith only [h,real_inner_le_norm x z,congrArg (fun t : ℝ=>‖z‖*t) eqn]

theorem laws (u v w : E) (first second : E→L[ℝ]ℝ)
    (f1 : ∀y,first (curve u v w y)=y) (f2 : ∀y,second (curve u v w y)=y^2)
    {lam h L U : ℝ} (lp : 0<lam) (la : lam<1) (hn : h≠0) (lu : L<U)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐy ∂μ,y∈Icc L U) (hv : ∀ᵐy ∂ν,y∈Icc L U)
    (am : lam≤μ.real {h}) (av : lam≤ν.real {h})
    (om : ‖∫y,curve u v w y ∂μ‖=infDist 0 (dataHull (curve u v w) lam h L U))
    (ov : ‖∫y,curve u v w y ∂ν‖=infDist 0 (dataHull (curve u v w) lam h L U)) : μ=ν := by
  let T := curve u v w
  let R := mix T lam h
  let H := dataHull T lam h L U
  let z := ∫y,T y ∂μ
  have ct : Continuous T := by unfold T curve;fun_prop
  have cr : Continuous R := continuous_const.add (ct.const_smul _)
  have zm : z∈H := memHull ct lp la hm am
  have zn : (∫y,T y ∂ν)∈H := memHull ct lp la hv av
  obtain ⟨bound,un⟩ := normals (convex_convexHull ℝ _) zm om
  have same : (∫y,T y ∂ν)=z := un _ zn (ov.trans om.symm)
  have each (y : ℝ) (hy : y∈Icc L U) : ⟪z,z⟫_ℝ ≤ ⟪z,R y⟫_ℝ :=
    bound _ (subset_convexHull ℝ _ ⟨y,hy,rfl⟩)
  obtain ⟨α,pa,sa,da,ia⟩ := residual ct lp la hm am
  obtain ⟨β,pb,sb,db,ib⟩ := residual ct lp la hv av
  letI := pa; letI := pb
  have ra : (∫y,R y ∂α)=z := ia.symm
  have rb : (∫y,R y ∂β)=z := ib.symm.trans same
  have zpos : z≠0 := by
    intro eqz
    have e := (second.integral_comp_comm (integrable_on cr α sa)).trans (congrArg second ra)
    have sr (y) : second (R y)=lam*h^2+(1-lam)*y^2 := by simp [R,mix,T,f2]
    simp only [sr,eqz,map_zero] at e
    have ee : Integrable (fun y : ℝ=>(1-lam)*y^2) α :=
      (integrable_on (continuous_id.pow 2) α sa).const_mul _
    rw [integral_add (integrable_const (lam*h^2)) ee] at e
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at e
    have non := integral_nonneg (μ:=α) (fun y : ℝ=>mul_nonneg (sub_pos.mpr la).le (sq_nonneg y))
    linarith only [e,non,mul_pos lp (sq_pos_of_ne_zero hn)]
  let A := ⟪z,u⟫_ℝ
  let B := ⟪z,v⟫_ℝ
  let C := ⟪z,w⟫_ℝ
  have valT (y : ℝ) : ⟪z,T y⟫_ℝ=CubicContact.poly A B C y := by
    simp [T,curve,CubicContact.poly,A,B,C,inner_add_right,real_inner_smul_right,mul_comm]
  have valR (y : ℝ) : ⟪z,R y⟫_ℝ=lam*⟪z,T h⟫_ℝ+(1-lam)*CubicContact.poly A B C y := by
    simp only [R,mix,inner_add_right,real_inner_smul_right,valT]
  have abc : A≠0 ∨ B≠0 ∨ C≠0 := by
    by_cases a0 : A=0
    case neg => exact Or.inl a0
    by_cases b0 : B=0
    case neg => exact Or.inr (Or.inl b0)
    by_cases c0 : C=0
    case neg => exact Or.inr (Or.inr c0)
    exfalso
    have e := integral_inner (𝕜:=ℝ) (integrable_on cr α sa) z
    rw [ra] at e
    have nn (y : ℝ) : ⟪z,R y⟫_ℝ=0 := by simp [valR,valT,CubicContact.poly,a0,b0,c0]
    simp only [nn,integral_zero] at e
    exact (real_inner_self_pos.mpr zpos).ne' e.symm
  obtain ⟨l,_,s,_,cover⟩ := CubicContact.sites lu abc
  have supp (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (sp : ∀ᵐy ∂ρ,y∈Icc L U)
      (er : (∫y,R y ∂ρ)=z) : ∀ᵐy ∂ρ,y=l ∨ y=s := by
    filter_upwards [sp,exposed cr ρ sp er each] with y hy ey
    apply cover _ hy
    intro k hk
    have ineq := ey.le.trans (each k hk)
    rw [valR,valR] at ineq
    exact le_of_mul_le_mul_left (le_of_add_le_add_left ineq) (sub_pos.mpr la)
  have moment (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (sp : ∀ᵐy ∂ρ,y∈Icc L U)
      (er : (∫y,R y ∂ρ)=z) : lam*h+(1-lam)*(∫y,y ∂ρ)=first z := by
    have e := (first.integral_comp_comm (integrable_on cr ρ sp)).trans (congrArg first er)
    have fr (y) : first (R y)=lam*h+(1-lam)*y := by simp [R,mix,T,f1]
    simp only [fr] at e
    have int : Integrable (fun y : ℝ=>(1-lam)*y) ρ := (integrable_on continuous_id ρ sp).const_mul _
    rw [integral_add (integrable_const (lam*h)) int,integral_const_mul (1-lam) (fun y : ℝ=>y)] at e
    simpa using e
  have j := (moment α sa ra).trans (moment β sb rb).symm
  have eqm := ident (supp α sa ra) (supp β sb rb) (mul_left_cancel₀ (sub_pos.mpr la).ne' (add_left_cancel j))
  rw [da,db,eqm]

end CubicUnique
#print axioms CubicUnique.laws


