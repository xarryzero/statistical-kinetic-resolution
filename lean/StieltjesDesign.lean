import StieltjesPhysical
import Mathlib.Order.Interval.Finset.Fin
open Finset MeasureTheory Polynomial Set Matrix
open scoped BigOperators
namespace StieltjesDesign
open StieltjesMoments StieltjesPhysical
noncomputable section

def poles {m} (t : Fin m→ℝ) (j : Fin m) := -(t j)⁻¹
def measurement (t : ℝ) (μ : Measure ℝ) := ∫ x : ℝ,(1+t*x)⁻¹ ∂μ
def baseline {r} (x W : Fin r→ℝ) (t : ℝ) := ∑ i,W i*(1+t*x i)⁻¹
def timeAdmissible {m r} (t σ : Fin m→ℝ) (x W : Fin r→ℝ) (η : ℝ) (μ : Measure ℝ) :=
    IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ,0≤y) ∧
      ∀ j, |measurement (t j) μ-baseline x W (t j)|≤η*σ j

theorem pole_order {m} (t : Fin m→ℝ) (ht : StrictMono t) (h₀ : ∀ j,0<t j) :
    StrictMono (poles t) ∧ ∀ j,poles t j<0 := by
  refine ⟨fun i j hij=>neg_lt_neg (inv_strictAnti₀ (h₀ i) (ht hij)),fun j=>neg_neg_of_pos (inv_pos.mpr (h₀ _))⟩

theorem raw_scale {m r} (t : Fin m→ℝ) (h₀ : ∀ j,0<t j) (x W : Fin r→ℝ) (j : Fin m) :
    baseline x W (t j)=(t j)⁻¹*StieltjesPerturbRaw.obs (poles t) x W j := by
  unfold baseline StieltjesPerturbRaw.obs poles
  rw [mul_sum]; apply sum_congr rfl; intro i _
  rw [show 1+t j*x i=t j*(x i- -(t j)⁻¹) by field_simp [(h₀ j).ne']; ring]
  simp [mul_assoc,mul_left_comm,mul_comm]

theorem physical_equiv {m r} (t σ : Fin m→ℝ) (h₀ : ∀ j,0<t j) (x W : Fin r→ℝ) (η : ℝ) (μ : Measure ℝ) :
    timeAdmissible t σ x W η μ ↔
      admissible (poles t) (StieltjesPerturbRaw.obs (poles t) x W) (fun j=>η*(t j*σ j)) μ := by
  have eq (j : Fin m) : measurement (t j) μ-baseline x W (t j)=
    (t j)⁻¹*(reading (poles t j) μ-StieltjesPerturbRaw.obs (poles t) x W j) := by
    rw [measurement,raw_reading (h₀ j),raw_scale _ h₀ _ _ j,mul_sub]; rfl
  have b (j : Fin m) : |measurement (t j) μ-baseline x W (t j)|≤η*σ j ↔
        |reading (poles t j) μ-StieltjesPerturbRaw.obs (poles t) x W j|≤η*(t j*σ j) := by
    rw [eq,abs_mul,abs_of_pos (inv_pos.mpr (h₀ j)), inv_mul_eq_div]
    rw [div_le_iff₀ (h₀ j)]; ring_nf
  exact and_congr_right fun _=>and_congr_right fun _=>forall_congr' b

theorem sign_order {m : ℕ} (p : Fin m→ℝ) (hp : StrictMono p) (j : Fin m) :
    |weight p j| * (StieltjesLift.comp p j).eval (p j)=(-1:ℝ)^(m-1-j.val) := by
  let s:=univ.erase j
  have eq (i : Fin m) (hi : i∈s) :
      p j-p i=(if j < i then (-1:ℝ) else 1)*|p j-p i| := by
    by_cases h : j < i
    · rw [if_pos h,abs_of_neg (sub_neg.mpr (hp h))]; ring
    · have hne : i≠j:=ne_of_mem_erase hi
      rw [if_neg h,abs_of_pos (sub_pos.mpr (hp (lt_of_le_of_ne (le_of_not_gt h) hne)))]; ring
  have seteq : s.filter (fun i=>j < i)=Finset.Ioi j := by ext i; simp [s]; exact fun h=>h.ne'
  have signs : ∏ i∈s,(if j < i then (-1:ℝ) else 1)=(-1:ℝ)^(m-1-j.val) := by
    classical
    rw [←prod_filter,prod_const,seteq,Fin.card_Ioi]
  have prod1 : ∏ i∈s,(p j-p i)=(-1:ℝ)^(m-1-j.val)*∏ i∈s,|p j-p i| := by
    rw [←signs,←prod_mul_distrib]; exact prod_congr rfl eq
  have sep : ∏ i∈s,(p j-p i) ≠0 := prod_ne_zero_iff.mpr (fun i hi=>sub_ne_zero.mpr (fun h=>(ne_of_mem_erase hi) (hp.injective h).symm))
  have absn : |∏ i∈s,(p j-p i)| ≠0 := abs_ne_zero.mpr sep
  have vv : |∏ i∈s,(p j-p i)|=∏ i∈s,|p j-p i| := by rw [abs_prod]
  change |weight p j| * (Lagrange.nodal s p).eval (p j)=_
  rw [Lagrange.eval_nodal]
  have w : weight p j=(∏ i∈s,(p j-p i))⁻¹ := by simp [weight,Lagrange.nodalWeight,s]
  rw [w,abs_inv,prod1,←vv]
  simp [abs_mul,abs_pow,mul_left_comm,mul_comm,mul_assoc,absn]

theorem one_based {r} (j : Fin (2*r)) : (-1:ℝ)^(2*r-1-j.val)=(-1:ℝ)^(j.val+1) := by
  have he : Even (2*r-1-j.val) ↔ Even (j.val+1) := by rw [Nat.even_iff,Nat.even_iff]; omega
  simp only [neg_one_pow_eq_ite,he]

/-- Public-facing experiment expressed in the instrument's unrescaled readings. -/
theorem time_max {r} (hr : 0<r) (τ σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η L eps : ℝ)
    (hτ : StrictMono τ) (hτp : ∀ j,0<τ j) (hx : Function.Injective x)
    (hz : ∀ i,z≠x i) (hw : ∀ i,0<W i) (hn : ∑ i,W i=1)
    (hσ : ∀ j,0≤σ j) (hact : ∃ j,0<σ j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hzp : 0<z) (hδ : ∀ i,|ClusterGram.scale x (StieltjesPerturbRaw.tilt (poles τ) x W) z i|≤eps) (hη : 0<η)
    (small : let p:=poles τ; let w:=StieltjesPerturbRaw.tilt p x W
       let a:=StieltjesPerturbRaw.poleWidth p (fun j=>τ j*σ j); let t:=StieltjesPerturbPole.t p a x w z η
       2*(StieltjesPerturb.F t)^2*(2+t)*(r*(eps/L)^2)<((1-StieltjesPerturb.F t)/2)^2)
    (small' : let p:=poles τ; let w:=StieltjesPerturbRaw.tilt p x W
       let a:=StieltjesPerturbRaw.poleWidth p (fun j=>τ j*σ j); let t:=StieltjesPerturbPole.t p a x w z η
       r*eps*Real.sqrt t < L*((1-StieltjesPerturb.F t)/2)) :
    let p:=poles τ
    let w:=StieltjesPerturbRaw.tilt p x W
    let b:=fun j=>τ j*σ j
    let a:=StieltjesPerturbRaw.poleWidth p b
    let t:=StieltjesPerturbPole.t p a x w z η
    let Gs:=StieltjesGram.gram r p (StieltjesPerturbRaw.obs p x W) (fun j=>η*b j)
    let Kz:=StieltjesGram.vec r z ⬝ᵥ (Gs⁻¹ *ᵥ StieltjesGram.vec r z)
    let A:=(den p).eval z/Kz
    IsGreatest {m : ℝ | ∃ μ : Measure ℝ,timeAdmissible τ σ x W η μ ∧ m=μ.real {z}} A ∧
    (∃ (y d : Fin (r+1)→ℝ) (i₀ : Fin (r+1)) (μ : Measure ℝ),
      Function.Injective y ∧ y i₀=z ∧ (∀ i,0<y i) ∧ (∀ i,0<d i) ∧ ∑ i,d i=1 ∧ d i₀=A ∧
      timeAdmissible τ σ x W η μ ∧ μ.real {z}=A ∧
      (∀ f : ℝ→ℝ,(∫ k, f k ∂μ)=∑ i,d i*f (y i)) ∧
      (∀ ν : Measure ℝ,timeAdmissible τ σ x W η ν → ν.real {z}=A → ν=μ) ∧
      ∀ j,measurement (τ j) μ=baseline x W (τ j)+(-1:ℝ)^(j.val+1)*η*σ j) ∧
    |A/((den p).eval z*ClusterCardinal.massScale x w z)-
      (StieltjesPerturb.F t-2*(StieltjesPerturb.F t)^2*StieltjesPerturbPole.corr p a x w z)| ≤
      (StieltjesPerturb.F t)^2*max 1 t*(r*(eps/L)^2) := by
  let p:=poles τ
  let b:=fun j=>τ j*σ j
  have non (j) : 0≤b j := mul_nonneg (hτp j).le (hσ j)
  have act : ∃ j,0<b j := hact.imp (fun j h=>mul_pos (hτp j) h)
  obtain ⟨hp,hpp⟩:=pole_order τ hτ hτp
  obtain ⟨opt,y,d,i₀,μ,hi,hat,py,pd,ms,da,feas,query,ints,rows,huniq,_,_⟩:=
    physical_max hr p b x W z η L eps hp.injective hpp hx hz hw hn non act hL hxl hzp hδ hη small small'
  have eqset : {m : ℝ | ∃ ν : Measure ℝ,timeAdmissible τ σ x W η ν ∧ m=ν.real {z}}=
      masses p (StieltjesPerturbRaw.obs p x W) (fun j=>η*b j) z := by
    ext m; simp only [masses,mem_setOf_eq,physical_equiv τ σ hτp x W η]; rfl
  refine ⟨eqset ▸ opt,⟨y,d,i₀,μ,hi,hat,py,pd,ms,da,(physical_equiv _ _ hτp _ _ _ _).mpr feas,query,ints,fun ν ok ha=>huniq ν ((physical_equiv _ _ hτp _ _ _ _).mp ok) ha,?_⟩,?_⟩
  · intro j
    rw [measurement,raw_reading (hτp j),raw_scale τ hτp]
    change (τ j)⁻¹*reading (p j) μ=_
    rw [rows j]; unfold StieltjesPerturbRaw.poleWidth
    have eq:= (sign_order p hp j).trans (one_based j)
    dsimp only [p,b] at *; rw [←eq]
    field_simp [(hτp j).ne']; ring
  · have err:=StieltjesPerturbRaw.raw_inverse_error hr p b x W z η L eps hp.injective hpp hx hz hw hn
        non act hL hxl hδ hη
    dsimp only at err ⊢
    let K:=StieltjesGram.vec r z ⬝ᵥ ((StieltjesGram.gram r p (StieltjesPerturbRaw.obs p x W) (fun j=>η*b j))⁻¹ *ᵥ StieltjesGram.vec r z)
    let d0:=(den p).eval z
    let ω:=ClusterCardinal.massScale x (StieltjesPerturbRaw.tilt p x W) z
    have dp : d0≠0 := (StieltjesLift.den_pos hpp hzp.le).ne'
    have cancel : d0/K/(d0*ω)=(ω*K)⁻¹ := by
      simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,dp]
    rw [cancel]
    exact err

end
end StieltjesDesign