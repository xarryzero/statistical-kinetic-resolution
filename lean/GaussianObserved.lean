import GaussianIsotropy
import GaussianCoordinates

open Set MeasureTheory ProbabilityTheory Complex GaussianIsotropy
open scoped InnerProductSpace BigOperators
noncomputable section
namespace GaussianObserved
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def average {N : ℕ} (x : Fin N→E) : E := (N:ℝ)⁻¹ • ∑i,x i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem avg_cont {N : ℕ} : Continuous (@average E _ _ N) := by unfold average; fun_prop

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] [BorelSpace E] in
theorem prod_integral {N : ℕ} (ρ : Measure E) [IsProbabilityMeasure ρ]
    (f : Fin N→E→ℂ) :
    ∫x : Fin N→E, ∏i,f i (x i) ∂Measure.pi (fun _ : Fin N=>ρ)=∏i,∫y,f i y ∂ρ := by
  let m : ∀_ : Fin N,MeasureSpace E := fun _=>⟨ρ⟩
  have sig : ∀i : Fin N,SigmaFinite (@volume E (m i)) := fun _=>inferInstanceAs (SigmaFinite ρ)
  exact @integral_fintype_prod_eq_prod ℂ _ (Fin N) _ (fun _=>E) f m sig

theorem mean_law {n N : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m : E) (v : NNReal) (hN : 0<N) :
    (Measure.pi (fun _ : Fin N=>law b m v)).map average=law b m (v/N) := by
  let μ:=law b m v
  let a:ℝ:=(N:ℝ)⁻¹
  have M : Measurable (@average E _ _ N) := avg_cont.measurable
  letI : IsProbabilityMeasure ((Measure.pi (fun _ : Fin N=>law b m v)).map average) := isProbabilityMeasure_map M.aemeasurable
  apply Measure.ext_of_charFun;funext t
  have cf : Continuous (fun x : E=>cexp (↑⟪x,t⟫_ℝ*I)) := by fun_prop
  rw [characteristic,charFun_apply,integral_map M.aemeasurable cf.aestronglyMeasurable]
  have eq (x : Fin N→E) : cexp (↑⟪average x,t⟫_ℝ*I)=∏i,cexp (↑⟪x i,a • t⟫_ℝ*I) := by
    rw [←Complex.exp_sum];congr 1
    simp [average,a,real_inner_smul_left,real_inner_smul_right,sum_inner,Finset.sum_mul,Finset.mul_sum]
  simp_rw [eq]
  rw [prod_integral (law b m v) (fun _ : Fin N => fun y : E => cexp (↑⟪y,a • t⟫_ℝ*I))]
  change (∏ _i : Fin N,charFun μ (a • t))=_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,show charFun μ (a • t)=_ from characteristic b m _ _]
  rw [←Complex.exp_nat_mul];congr 1
  have nn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have nC : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [a,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N),NNReal.coe_div,NNReal.coe_natCast]
  push_cast;field_simp;ring


open GaussianCoordinates MeasureTheory.Measure
theorem density_pi {n : ℕ} (m : Fin n→ℝ) :
    Measure.pi (fun i => gaussianReal (m i) 1)=
    volume.withDensity (fun x => ENNReal.ofReal (GaussianContinuity.pdf m x)) := by
  apply Measure.pi_eq
  intro s hs
  have hNN (x) : 0≤GaussianContinuity.pdf m x := Finset.prod_nonneg (fun i _=>gaussianPDFReal_nonneg _ _ _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),←ofReal_integral_eq_lintegral_ofReal
    (GaussianContinuity.pdf_int m).integrableOn (ae_of_all _ hNN)]
  rw [volume_pi,Measure.restrict_pi_pi]
  let ms : ∀_ : Fin n,MeasureSpace ℝ := fun i=>⟨volume.restrict (s i)⟩
  have sig : ∀i : Fin n,SigmaFinite (@volume ℝ (ms i)) := fun i=>inferInstanceAs (SigmaFinite (volume.restrict (s i)))
  have eq:= @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ)
    (fun i x => gaussianPDFReal (m i) 1 x) ms sig
  change (∫ x,GaussianContinuity.pdf m x ∂Measure.pi (fun i=>volume.restrict (s i)))=
    ∏i,∫x in s i,gaussianPDFReal (m i) 1 x at eq
  rw [eq,ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (fun _=>gaussianPDFReal_nonneg _ _ _))]
  apply Finset.prod_congr rfl;intro i _
  rw [gaussianReal_apply _ (one_ne_zero : (1:NNReal)≠0),ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal _ _).integrableOn (ae_of_all _ fun _=>gaussianPDFReal_nonneg _ _ _)]
  rfl

def coordLaw {n} (m : ℝ×V n) : Measure (ℝ×V n) := (gaussianReal m.1 1).prod (Measure.pi (fun i=>gaussianReal (m.2 i) 1))
theorem prob_law {n} (f : ℝ×V n→ℝ) (m : ℝ×V n) : prob f m=∫x,f x ∂coordLaw m := by
  have mp : Measurable (GaussianContinuity.pdf m.2) := by
    exact Finset.measurable_prod _ (fun i _=>(measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i))
  rw [coordLaw,density_pi,gaussianReal_of_var_ne_zero _ (one_ne_zero : (1:NNReal)≠0),
    prod_withDensity (measurable_gaussianPDF _ _) mp.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul]
  · rw [prob,volume_eq_prod];apply integral_congr_ae;filter_upwards with x
    simp [joint,gaussianPDF,smul_eq_mul,gaussianPDFReal_nonneg,
      (show 0≤GaussianContinuity.pdf m.2 x.2 from Finset.prod_nonneg (fun i _=>gaussianPDFReal_nonneg (m.2 i) 1 (x.2 i))),mul_comm,mul_assoc,mul_left_comm]
  · exact ((measurable_gaussianPDF _ _).comp measurable_fst).mul (mp.ennreal_ofReal.comp measurable_snd)
  · filter_upwards with x; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top

omit [MeasurableSpace E] [BorelSpace E] in
theorem adapted {n : ℕ} (hn : Module.finrank ℝ E=n+1) (axis : E) (ha : ‖axis‖=1) :
    ∃b : OrthonormalBasis (Fin (n+1)) ℝ E,b 0=axis := by
  let S : Set (Fin (n+1)) := {0}
  let u : Fin (n+1)→E := fun _=>axis
  have ortho : Orthonormal ℝ (S.restrict u) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have eq : i=j := Subtype.ext (i.property.trans j.property.symm)
    simp [eq,S,u,Set.restrict,real_inner_self_eq_norm_sq,ha]
  obtain ⟨b,h⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq (by simpa using hn)
  exact ⟨b,h 0 rfl⟩

omit [FiniteDimensional ℝ E] in
def coords {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) : E ≃ᵐ (Fin n→ℝ) :=
  (b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)).toHomeomorph.toMeasurableEquiv

omit [FiniteDimensional ℝ E] in
theorem coords_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (y : E) (i : Fin n) :
    coords b y i=⟪b i,y⟫_ℝ := b.repr_apply_apply y i

omit [FiniteDimensional ℝ E] in
theorem map_coords {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (m : E) (v : NNReal) :
    (law b m v).map (coords b)=Measure.pi (fun i => gaussianReal ⟪b i,m⟫_ℝ v) := by
  rw [law,Measure.map_map (coords b).measurable (syn_cont b).measurable]
  have eq : (coords b) ∘ synthesis b=id := by
    funext x;apply (coords b).symm.injective
    rw [Function.comp_apply,MeasurableEquiv.symm_apply_apply];change synthesis b x=b.repr.symm ((WithLp.equiv 2 _).symm x)
    exact b.sum_repr_symm _
  rw [eq,Measure.map_id]

def affine (a d : ℝ) (ha : a≠0) : ℝ ≃ᵐ ℝ where
  toFun x:=a*(x-d)
  invFun x:=x/a+d
  left_inv x:=by field_simp
  right_inv x:=by field_simp;ring
  measurable_toFun:=by change Measurable (fun x:ℝ=>a*(x-d));fun_prop
  measurable_invFun:=by change Measurable (fun x:ℝ=>x/a+d);fun_prop

def split (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0

omit [FiniteDimensional ℝ E] in
def chart {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E) (a : ℝ) (a0:a≠0) (d : Fin (n+1)→ℝ) :=
  ((coords b).trans (MeasurableEquiv.piCongrRight (fun i=>affine a (d i) a0))).trans (split n)

theorem affine_pres {N : ℕ} (hN : 0<N) (m d : ℝ) :
    MeasurePreserving (affine (Real.sqrt N) d (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
      (gaussianReal m (1/(N:NNReal))) (gaussianReal (Real.sqrt N*(m-d)) 1) := by
  let a:=Real.sqrt (N:ℝ)
  have ha : 0<a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  refine ⟨(affine a d ha.ne').measurable,?_⟩
  change Measure.map ((fun x:ℝ=>a*x) ∘ (fun x:ℝ=>x+ -d)) _=_
  rw [←Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_add_const,gaussianReal_map_const_mul]
  congr 1
  apply NNReal.eq
  simp [a,NNReal.coe_div,Real.sq_sqrt (Nat.cast_nonneg N),hN.ne']

set_option maxHeartbeats 1200000 in
omit [FiniteDimensional ℝ E] in
theorem chart_law {n N : ℕ} (hN : 0<N) (b : OrthonormalBasis (Fin (n+1)) ℝ E)
    (d : Fin (n+1)→ℝ) (y : E) :
    let g:=chart b (Real.sqrt N) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne' d
    (law b y (1/(N:NNReal))).map g=coordLaw (g y) := by
  let a:=Real.sqrt (N:ℝ)
  have ha : 0<a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let ν := fun i => gaussianReal (a*(⟪b i,y⟫_ℝ-d i)) 1
  have p1 : MeasurePreserving (coords b) (law b y (1/(N:NNReal)))
      (Measure.pi (fun i => gaussianReal ⟪b i,y⟫_ℝ (1/(N:NNReal)))) := ⟨(coords b).measurable,map_coords ..⟩
  have p2:=measurePreserving_pi _ ν (fun i=>affine_pres hN ⟪b i,y⟫_ℝ (d i))
  have p3:=measurePreserving_piFinSuccAbove ν (0:Fin (n+1))
  have all:=(p3.comp (p2.comp p1)).map_eq
  dsimp only
  calc
    _=(ν 0).prod (Measure.pi fun j=>ν (Fin.succAbove 0 j)) := all
    _=_ := by
      unfold coordLaw
      congr 1
      · change gaussianReal _ 1=gaussianReal (a*(coords b y 0-d 0)) 1
        rw [coords_apply]
      · apply congrArg Measure.pi;funext i
        rw [Fin.zero_succAbove]
        change gaussianReal _ 1=gaussianReal (a*(coords b y i.succ-d i.succ)) 1
        rw [coords_apply]

def observedFeasible {P X : Type*} [MeasurableSpace X] (C : Set P) (μ : P→Measure X) (m : P) (α β : ℝ) :=
  ∃T : X→ℝ,Measurable T ∧ (∀x,T x∈Icc 0 1) ∧ (∫x,T x ∂μ m)≤α ∧
    ∀y∈C,(∫x,1-T x ∂μ y)≤β

theorem transport {n : ℕ} {X P : Type*} [MeasurableSpace X] (g : X≃ᵐ(ℝ×V n))
    (μ : P→Measure X) (c : P→ℝ×V n) (lawEq : ∀y,(μ y).map g=coordLaw (c y))
    (C : Set P) (m : P) (α β : ℝ) :
    observedFeasible C μ m α β ↔ feasible C c m α β := by
  have push (f : ℝ×V n→ℝ) (hf : Measurable f) (y : P) :
      prob f (c y)=∫x,f (g x) ∂μ y := by rw [prob_law,←lawEq y,integral_map g.measurable.aemeasurable hf.aestronglyMeasurable]
  constructor
  · rintro ⟨f,mf,bf,fh,ft⟩
    let T : GaussianExperiment.Test (V n) := ⟨f∘g.symm,mf.comp g.symm.measurable,fun _=>bf _⟩
    refine ⟨T,?_,?_⟩
    · rw [push _ T.measurable];simpa [T,Function.comp_def] using fh
    · intro y hy;rw [push _ (measurable_const.sub T.measurable)]
      simpa [T,Function.comp_def] using ft y hy
  · rintro ⟨T,th,tt⟩
    exact ⟨T.p∘g,T.measurable.comp g.measurable,fun _=>T.bound _,(push _ T.measurable m) ▸ th,
      fun y hy=>(push _ (measurable_const.sub T.measurable) y) ▸ tt y hy⟩

def readout {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {n} (W : X ≃L[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E) (v : NNReal) (y : E) : Measure X :=
  (law b y v).map W.symm

set_option maxHeartbeats 900000 in
theorem physical_average_test {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {n N : ℕ} (hN : 0<N) (W : X ≃L[ℝ] E) (bref : OrthonormalBasis (Fin (n+1)) ℝ E)
    (C : Set E) (m : E) (ne : C.Nonempty) (cv : Convex ℝ C) (gap : 0<Metric.infDist m C) :
    let D:=Metric.infDist m C
    let μ:=readout W bref (1/(N:NNReal))
    IsLeast {b : ℝ | observedFeasible C μ m b b} (GaussianDecision.Phi (-(Real.sqrt N*D/2))) ∧
    ∀z₁ z₂ : ℝ,0<z₁+z₂ → (observedFeasible C μ m (GaussianDecision.Phi (-z₁)) (GaussianDecision.Phi (-z₂)) ↔
        ⌈((z₁+z₂)/D)^2⌉₊≤N) := by
  let D:=Metric.infDist m C
  let a:=Real.sqrt (N:ℝ)
  have ap : 0<a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  obtain ⟨z,hz,e,en,_,start,finish,side,perp⟩ := PhysicalDecision.separating_coordinates C ne cv m a ap gap
  have hn : Module.finrank ℝ E=n+1 := by simpa using Module.finrank_eq_card_basis bref.toBasis
  obtain ⟨b,b0⟩ := adapted hn e en
  let d (i : Fin (n+1)) := ⟪b i,m⟫_ℝ+(if i=0 then D/2 else 0)
  let g:=chart b a ap.ne' d
  let k := W.toHomeomorph.toMeasurableEquiv.trans g
  let μ:=readout W bref (1/(N:NNReal))
  have preserve (y : E) : (μ y).map k=coordLaw (g y) := by
    rw [show μ y=(law b y (1/(N:NNReal))).map W.symm by rw [←basis_invariant bref b];rfl,
      Measure.map_map k.measurable W.symm.continuous.measurable]
    have eq : k∘(W.symm : E→X)=g := by funext x;change g (W (W.symm x))=g x;rw [W.apply_symm_apply]
    rw [eq];exact chart_law hN b d y
  have first (y : E) : (g y).1=a*(⟪e,y-m⟫_ℝ-D/2) := by
    change a*(coords b y 0-d 0)=_
    rw [coords_apply];dsimp [d];rw [b0,inner_sub_right];ring
  have tail (y : E) (i : Fin n) : (g y).2 i = a*(⟪b i.succ,y⟫_ℝ-⟪b i.succ,m⟫_ℝ) := by
    change a*(coords b y i.succ-d i.succ)=_
    rw [coords_apply];simp [d]
  have continuous : Continuous g := by
    change Continuous (fun y=>((g y).1,(g y).2))
    apply Continuous.prodMk
    · simp_rw [first];fun_prop
    · apply continuous_pi;intro i;simp_rw [tail];fun_prop
  have same : (g z).2=(g m).2 := by
    funext i
    have hi : ⟪b i.succ,z-m⟫_ℝ=0 := by
      rw [sub_eq_zero.mp perp,real_inner_smul_right]
      have ortho : ⟪b i.succ,e⟫_ℝ=0 := by rw [←b0];exact b.orthonormal.inner_eq_zero (Fin.succ_ne_zero i)
      rw [ortho,mul_zero]
    rw [inner_sub_right] at hi
    rw [tail z i,tail m i,sub_eq_zero.mp hi]
  have s : (g m).1=-(a*D/2) := (first m).trans start
  have t : (g z).1=a*D/2 := (first z).trans finish
  have sd (y : E) (hy : y∈C) : a*D/2≤(g y).1 := (side y (subset_closure hy)).trans_eq (first y).symm
  have hhalf : 0≤a*D/2 := by dsimp [D];positivity
  have T:=transport k μ g preserve C m
  dsimp only
  constructor
  · have H:=risk continuous hz hhalf s t same sd
    exact ⟨(T _ _).mpr H.1,fun x hx=>H.2 ((T _ _).mp hx)⟩
  · intro z₁ z₂ hsum
    rw [T,boundary continuous hz hhalf s t same sd,show 2*(a*D/2)=Real.sqrt N*D by ring]
    exact GaussianDecision.budget_iff N gap hsum

theorem raw_average {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {n N : ℕ} (hN : 0<N) (W : X ≃L[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E) (μ : E) (v : NNReal) :
    (Measure.pi (fun _ : Fin N=>readout W b v μ)).map (fun x=>(N:ℝ)⁻¹ • ∑i,x i)=readout W b (v/N) μ := by
  let P:=law b μ v
  let H : (Fin N→E)→(Fin N→X) := fun x i=>W.symm (x i)
  have rawP : MeasurePreserving W.symm P (readout W b v μ) := ⟨W.symm.continuous.measurable,rfl⟩
  letI : IsProbabilityMeasure (readout W b v μ) := isProbabilityMeasure_map W.symm.continuous.aemeasurable
  have all : MeasurePreserving H (Measure.pi (fun _ : Fin N=>P)) (Measure.pi (fun _ : Fin N=>readout W b v μ)) :=
    measurePreserving_pi _ _ (fun _=>rawP)
  rw [←all.map_eq,Measure.map_map (by fun_prop) all.measurable,readout,←mean_law b μ v hN,
    Measure.map_map W.symm.continuous.measurable avg_cont.measurable]
  apply congrArg (fun f=>Measure.map f _)
  funext x;dsimp [Function.comp_def,H,average];rw [map_smul,_root_.map_sum]

omit [FiniteDimensional ℝ E] in
theorem raw_projection {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (W : X ≃L[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (v : NNReal) (μ : E) (u : X) :
    let w:=∑i,⟪W.symm (b i),u⟫_ℝ • b i
    (readout W b v μ).map (fun x=>⟪x,u⟫_ℝ)=
      gaussianReal ⟪W.symm μ,u⟫_ℝ (v*⟨‖w‖^2,sq_nonneg _⟩) := by
  let w:=∑i,⟪W.symm (b i),u⟫_ℝ • b i
  have pairing (x : E) : ⟪x,w⟫_ℝ=⟪W.symm x,u⟫_ℝ := by
    have R:=congrArg (fun y : E=>⟪W.symm y,u⟫_ℝ) (b.sum_repr' x)
    simp only [_root_.map_sum,map_smul,sum_inner,real_inner_smul_left] at R
    rw [←R];simp only [w,inner_sum,real_inner_smul_right]
    apply Finset.sum_congr rfl;intro i _;rw [real_inner_comm x (b i),mul_comm]
  dsimp only
  rw [readout,Measure.map_map (by fun_prop) W.symm.continuous.measurable]
  have eq : (fun x : X=>⟪x,u⟫_ℝ) ∘ (W.symm:E→X)=(fun y : E=>⟪y,w⟫_ℝ) := by
    funext y;exact (pairing y).symm
  rw [eq,projected,pairing]

omit [FiniteDimensional ℝ E] in
theorem zero_readout {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {n N : ℕ} (hN : 0<N) (W : X ≃L[ℝ] E) (b : OrthonormalBasis (Fin (n+1)) ℝ E)
    (C : Set E) (m : E) (near : m∈closure C) :
    let μ:=readout W b (1/(N:NNReal))
    IsLeast {r : ℝ | observedFeasible C μ m r r} (1/2) ∧ ∀α β : ℝ,α+β<1 → ¬observedFeasible C μ m α β := by
  let a:=Real.sqrt (N:ℝ)
  have ap : 0<a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let g:=chart b a ap.ne' (fun _=>0)
  let k := W.toHomeomorph.toMeasurableEquiv.trans g
  let μ:=readout W b (1/(N:NNReal))
  have preserve (y:E) : (μ y).map k=coordLaw (g y) := by
    rw [show μ y=(law b y (1/(N:NNReal))).map W.symm from rfl,
      Measure.map_map k.measurable W.symm.continuous.measurable]
    have eq : k∘(W.symm : E→X)=g := by funext x;change g (W (W.symm x))=g x;rw [W.apply_symm_apply]
    rw [eq];exact chart_law hN b _ y
  have cont : Continuous g := by
    change Continuous (fun y=>((g y).1,(g y).2))
    apply Continuous.prodMk
    · change Continuous (fun y=>a*(coords b y 0-0));simp_rw [coords_apply];fun_prop
    · apply continuous_pi; intro i;change Continuous (fun y=>a*(coords b y i.succ-0));simp_rw [coords_apply];fun_prop
  have T:=transport k μ g preserve C m
  obtain ⟨min,ex⟩:=zero_separation g cont near
  exact ⟨⟨(T _ _).mpr min.1,fun r hr=>min.2 ((T _ _).mp hr)⟩,fun α β h hf=>ex α β h ((T _ _).mp hf)⟩
end GaussianObserved




