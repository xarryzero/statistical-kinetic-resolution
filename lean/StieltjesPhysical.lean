import StieltjesPerturbSupport
import StieltjesLift
import StieltjesUnique
import ClusterRemoteTools
open Finset Polynomial Matrix MeasureTheory Set
open scoped BigOperators
namespace StieltjesPhysical
open StieltjesMoments StieltjesPerturbRaw StieltjesPerturbMatrix
noncomputable section

def admissible {m} (p Y err : Fin m → ℝ) (μ : Measure ℝ) :=
    IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ,0≤y) ∧ ∀ j, |reading (p j) μ-Y j|≤err j

def masses {m} (p Y err : Fin m → ℝ) (z : ℝ) : Set ℝ :=
    {A | ∃ μ : Measure ℝ, admissible p Y err μ ∧ A=μ.real {z}}

theorem quadrature {r : ℕ} (hr : 0<r) (L : ℝ[X] →ₗ[ℝ] ℝ) (Q : ℝ[X]) (z : ℝ)
    (hz : 0<z) (hd : Q.natDegree=r) (hn : ∀ y : ℝ, Q.eval y=0 → 0<y)
    (hpos : ∀ f : ℝ[X], f≠0 → f.natDegree≤r → 0<L (f^2))
    (he : ∀ f : ℝ[X], f.natDegree≤r → L (Q*f)=f.eval z) :
    ∃ (n b : Fin (r+1)→ℝ) (k : Fin (r+1)), Function.Injective n ∧ n k=z ∧
      (∀ i,0<n i) ∧ (∀ i,0<b i) ∧ b k=(Q.eval z)⁻¹ ∧
      (∀ i,i≠k → Q.eval (n i)=0) ∧
      ∀ f : ℝ[X], f.natDegree≤2*r → L f=∑ i,b i*f.eval (n i) := by
  have hQ : Q≠0 := by intro h; simp [h] at hd; omega
  have hl : Q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hQ
  let invlc:=Q.leadingCoeff⁻¹
  let Q' := C invlc*Q
  have mQ : Q'.Monic := by simpa [Q',invlc,mul_comm] using monic_mul_leadingCoeff_inv hQ
  have dQ : Q'.natDegree=r := by unfold Q'; rw [natDegree_C_mul (show invlc≠0 from inv_ne_zero hl),hd]
  have un : 0<L 1 := by simpa using hpos 1 one_ne_zero (by simp)
  let L' := (L 1)⁻¹ • L
  have ln : L' 1=1 := by simp [L',un.ne']
  have positive (f : ℝ[X]) (hf : f≠0) (df : f.natDegree≤r) : 0<L' (f^2) := mul_pos (inv_pos.mpr un) (hpos f hf df)
  have rep (f : ℝ[X]) (hf : f.natDegree≤r) : L' (Q'*f)=((L 1)⁻¹*invlc)*f.eval z := by
    change (L 1)⁻¹*L ((C invlc*Q)*f)=_
    rw [mul_assoc,←smul_eq_C_mul,map_smul,smul_eq_mul,he f hf]; ring
  obtain ⟨n,b,k,hi,hat,bpos,_,bk,zeros,exactness⟩ := ClusterRealNodes.anchoredRecovery hr mQ dQ L' ln positive z _ rep
  have Qz : Q.eval z≠0 := by
    have h := hpos Q hQ hd.le; rw [pow_two,he Q hd.le] at h; exact h.ne'
  have zp (i : Fin (r+1)) (hh : i≠k) : Q.eval (n i)=0 := by
    have h := zeros i hh; simpa only [Q',eval_mul,eval_C,mul_eq_zero,show invlc≠0 from inv_ne_zero hl,false_or] using h
  refine ⟨n,fun i=>L 1*b i,k,hi,hat,fun i=>?_,fun i=>mul_pos un (bpos _),?_,zp,?_⟩
  · by_cases hh : i=k
    · simpa [hh,hat] using hz
    · exact hn _ (zp _ hh)
  · change L 1*b k=_
    rw [bk]; simp only [Q',eval_mul,eval_C]
    have nlc : invlc≠0 := inv_ne_zero hl
    field_simp [un.ne',nlc,Qz]; ring
  · intro f hf; have eq:=exactness f hf
    change (L 1)⁻¹*L f=_ at eq
    apply (mul_left_cancel₀ (inv_ne_zero un.ne'))
    rw [eq,mul_sum]; apply sum_congr rfl; intro i _
    field_simp [un.ne']; ring

theorem raw_reproducer {r} (p σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η : ℝ)
    (detG : IsUnit (G p (poleWidth p σ) x (tilt p x W) η).det) :
    let M:=G p (poleWidth p σ) x (tilt p x W) η
    let Q:=StieltjesGram.poly (M⁻¹ *ᵥ StieltjesGram.vec r z)
    ∀ f : ℝ[X], f.natDegree≤r →
      StieltjesLift.cornerL x W p (fun j=>η*poleWidth p σ j) (Q*f)=f.eval z := by
  dsimp only; intro f hf
  let M:=G p (poleWidth p σ) x (tilt p x W) η
  let B:=M⁻¹ *ᵥ StieltjesGram.vec r z
  let c : Fin (r+1)→ℝ := fun i=>f.coeff i.val
  have rep : StieltjesGram.poly c=f := from_poly f hf
  have eq := form p (poleWidth p σ) x (tilt p x W) η c B
  change c ⬝ᵥ (M *ᵥ B)=_ at eq
  have Mb : M *ᵥ B=StieltjesGram.vec r z := by dsimp only [B]; rw [mulVec_mulVec,M.mul_nonsing_inv detG,one_mulVec]
  rw [Mb,←StieltjesGram.eval_poly,rep] at eq
  rw [eq]; change (∑ i,tilt p x W i*((StieltjesGram.poly B*f).eval (x i)))+
    (∑ j,(η*poleWidth p σ j)*((StieltjesGram.poly B*f).eval (p j)))=_
  simp only [eval_mul,mul_sum]; congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem residue_scale {m} (p : Fin m→ℝ) (hp : Function.Injective p) (j : Fin m) :
    weight p j*(StieltjesLift.comp p j).eval (p j)=1 := by
  have non : (∏ i∈univ.erase j,(p j-p i))≠0 :=
    prod_ne_zero_iff.mpr (fun i hi=>sub_ne_zero.mpr (fun h=>(ne_of_mem_erase hi) (hp h).symm))
  simp only [StieltjesLift.comp,Lagrange.eval_nodal,weight,Lagrange.nodalWeight,Finset.prod_inv_distrib]
  exact inv_mul_cancel₀ non

/-- Explicit finite-parameter physical attainment including the fundamental bound for every competing law. -/
theorem physical_max {r} (hr : 0<r) (p σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η L eps : ℝ)
    (hpi : Function.Injective p) (hp : ∀ j,p j<0) (hx : Function.Injective x)
    (hz : ∀ i,z≠x i) (hw : ∀ i,0<W i) (hn : ∑ i,W i=1)
    (hσ : ∀ j,0≤σ j) (hact : ∃ j,0<σ j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hzp : 0<z) (hδ : ∀ i,|ClusterGram.scale x (tilt p x W) z i|≤eps) (hη : 0<η)
    (small : let t:=StieltjesPerturbPole.t p (poleWidth p σ) x (tilt p x W) z η
       2*(StieltjesPerturb.F t)^2*(2+t)*(r*(eps/L)^2)<((1-StieltjesPerturb.F t)/2)^2)
    (small' : let t:=StieltjesPerturbPole.t p (poleWidth p σ) x (tilt p x W) z η
       r*eps*Real.sqrt t < L*((1-StieltjesPerturb.F t)/2)) :
    let Gs:=StieltjesGram.gram r p (obs p x W) (fun j=>η*σ j)
    let Kz:=StieltjesGram.vec r z ⬝ᵥ (Gs⁻¹ *ᵥ StieltjesGram.vec r z)
    let A:=(den p).eval z/Kz
    IsGreatest (masses p (obs p x W) (fun j=>η*σ j) z) A ∧
    ∃ (y b : Fin (r+1)→ℝ) (i₀ : Fin (r+1)) (μ : Measure ℝ),
      Function.Injective y ∧ y i₀=z ∧ (∀ i,0<y i) ∧ (∀ i,0<b i) ∧ ∑ i,b i=1 ∧ b i₀=A ∧
      admissible p (obs p x W) (fun j=>η*σ j) μ ∧ μ.real {z}=A ∧
      (∀ f : ℝ→ℝ, (∫ t,f t ∂μ)=∑ i,b i*f (y i)) ∧
      (∀ j, reading (p j) μ=obs p x W j+η*poleWidth p σ j*(StieltjesLift.comp p j).eval (p j)) ∧
      (∀ ν : Measure ℝ,admissible p (obs p x W) (fun j=>η*σ j) ν → ν.real {z}=A → ν=μ) ∧
      (∀ i,i≠i₀ → (StieltjesGram.poly (Gs⁻¹ *ᵥ StieltjesGram.vec r z)).eval (y i)=0) ∧
      ∀ f : ℝ[X], f.natDegree≤2*r →
        StieltjesLift.cornerL x W p (fun j=>η*poleWidth p σ j) f=∑ i,(b i/(den p).eval (y i))*f.eval (y i) := by
  let w:=tilt p x W
  let a:=poleWidth p σ
  let M:=G p a x w η
  let B:=M⁻¹ *ᵥ StieltjesGram.vec r z
  let Q:=StieltjesGram.poly B
  let k:=K p a x w z η
  let T:=StieltjesLift.cornerL x W p (fun j=>η*a j)
  have sep (j : Fin (2*r)) (i : Fin r) : p j≠x i := by linarith [hp j,hxl i]
  have wp (i) : 0<w i := div_pos (hw _) (StieltjesLift.den_pos hp (hL.le.trans (hxl _)))
  have nn (j) : 0≤a j := mul_nonneg (abs_nonneg _) (hσ j)
  have act : ∃ j,0<a j := by
    obtain ⟨j,hj⟩:=hact
    have hnon : weight p j≠0 := by
      intro hh; have h:=residue_scale p hpi j; rw [hh,zero_mul] at h; exact zero_ne_one h
    exact ⟨j,mul_pos (abs_pos.mpr hnon) hj⟩
  have pos := strict_pos p a x w η hx wp nn act sep hη
  have hdet := determinant p a x w η pos
  have hmass0 := (ClusterGram.evalBasis hr x w z hx hz wp).1
  have hK : 0<k := (inverse_min _ _ _ _ _ _ pos hmass0).1
  have val : Q.eval z=k := by rw [show Q=StieltjesGram.poly B from rfl,StieltjesGram.eval_poly]; exact dotProduct_comm _ _
  obtain ⟨degreeQ,positiveQ⟩:=StieltjesPerturbSupport.reproducer_support hr p a x w z η L eps hx hz wp nn act hL hxl (fun i=>(hp i).le) hδ hη small small'
  have active : ∃ j,0<η*a j := act.imp (fun _ h=>mul_pos hη h)
  have posQ := StieltjesLift.strict_squares hx (fun i=>hL.le.trans (hxl i)) hw hp (fun j=>mul_nonneg hη.le (nn j)) active
  obtain ⟨y,wt,i₀,hi,hat,yp,pt,anch,zero_nodes,allq⟩:=quadrature hr T Q z hzp degreeQ positiveQ posQ
    (raw_reproducer p σ x W z η hdet)
  let b:=fun i=>wt i*(den p).eval (y i)
  obtain ⟨pb,sum1,byrow⟩:=StieltjesLift.physical_lift p hp x W (fun i=>hL.le.trans (hxl i)) hn
    (fun j=>η*a j) y wt (fun i=>(yp i).le) pt allq
  have anchor : b i₀=(den p).eval z/k := by unfold b; rw [anch,val,hat]; ring
  obtain ⟨μ,prob,_,supp,hAtom,integrate⟩:=ClusterRemoteTools.finiteLaw y b i₀ (fun i=>(pb i).le) sum1 0 (fun i=>(yp i).le)
  letI := prob
  have row (j : Fin (2*r)) : reading (p j) μ=obs p x W j+η*a j*(StieltjesLift.comp p j).eval (p j) := by
    rw [reading,integrate]; simpa only [obs,div_eq_mul_inv] using byrow j
  have feasible : admissible p (obs p x W) (fun j=>η*σ j) μ := by
    refine ⟨prob,supp,?_⟩
    intro j; rw [row,add_sub_cancel_left]
    dsimp only [a,poleWidth]; rw [abs_mul,abs_mul,abs_mul,abs_abs,abs_of_pos hη,abs_of_nonneg (hσ j)]
    have eq := congrArg abs (residue_scale p hpi j); rw [abs_mul,abs_one] at eq
    calc _=η*σ j*(|weight p j| * |(StieltjesLift.comp p j).eval (p j)|) := by ring
         _≤_ := by rw [eq,mul_one]
  have Graw := gram_eq p σ x W η hpi hp (fun i j=>(sep j i).symm) hn
  change StieltjesGram.gram _ _ _ _=M at Graw
  have upper (ν : Measure ℝ) (hv : admissible p (obs p x W) (fun j=>η*σ j) ν) :
      ν.real {z}≤(den p).eval z/k := by
    letI:=hv.1
    apply StieltjesGram.atom_inverse p (obs p x W) (fun j=>η*σ j) hpi hp ν hv.2.1 hv.2.2 z hzp.le
      (by rwa [Graw]) (by rw [Graw]; exact hK) |>.trans_eq
    rw [Graw]; rfl
  have eqA : μ.real {z}=(den p).eval z/k := (upper μ feasible).antisymm (by rwa [hat,anchor] at hAtom)
  have exact_at (f : ℝ[X]) (df : f.natDegree≤2*r) : T f=∑ i,(b i/(den p).eval (y i))*f.eval (y i) := by
    rw [allq f df]; apply sum_congr rfl; intro i _; dsimp [b]; rw [mul_div_cancel_right₀ _ (StieltjesLift.den_pos hp (yp i).le).ne']
  have unique (ν : Measure ℝ) (ok : admissible p (obs p x W) (fun j=>η*σ j) ν) (matchA : ν.real {z}=(den p).eval z/k) : ν=μ := by
    letI:=ok.1
    apply (StieltjesUnique.inverse_unique p _ _ hpi hp z hzp.le μ ν supp ok.2.1 feasible.2.2 ok.2.2 (by rwa [Graw]) ?_ ?_ ?_ (matchA.trans eqA.symm)).symm
    · rw [Graw]; intro j hj; exact (hp j).asymm (positiveQ (p j) hj)
    · rw [Graw]; exact hK
    · rw [Graw]; exact eqA
  dsimp only; rw [Graw]
  refine ⟨⟨⟨μ,feasible,eqA.symm⟩,?_⟩,y,b,i₀,μ,hi,hat,yp,pb,sum1,anchor,feasible,eqA,integrate,row,unique,zero_nodes,exact_at⟩
  rintro v ⟨ν,hν,rfl⟩; exact upper ν hν

end
end StieltjesPhysical