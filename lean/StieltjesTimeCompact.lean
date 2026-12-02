import StieltjesCompact
open Polynomial Finset MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
namespace StieltjesTimeCompact
open StieltjesMoments StieltjesPhysical StieltjesDesign StieltjesPerturbRaw

def feasible {r m} (t σ : Fin m→ℝ) (x w : Fin r→ℝ) (η : ℝ) (μ : Measure ℝ) (θ : ℝ) :=
  IsFiniteMeasure μ ∧ 0≤θ ∧ μ.real univ+θ=1 ∧ (∀ᵐ y ∂μ,0≤y) ∧
    ∀j,|measurement (t j) μ-baseline x w (t j)|≤η*σ j

/-- Raw measurement box equivalence also for subprobabilities on finite rates. -/
theorem box {r m} (t σ : Fin m→ℝ) (tp : ∀j,0<t j) (x w : Fin r→ℝ) (η : ℝ) (μ : Measure ℝ)
    (raw : ∀j,|measurement (t j) μ-baseline x w (t j)|≤η*σ j) :
    ∀j,|reading (poles t j) μ-obs (poles t) x w j|≤η*(t j*σ j) := by
  intro j
  have hyp:=raw j
  rw [measurement,raw_reading (tp j),raw_scale _ tp _ _ j] at hyp
  change |(t j)⁻¹*reading (poles t j) μ-(t j)⁻¹*obs (poles t) x w j|≤_ at hyp
  rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (tp j)),inv_mul_eq_div] at hyp
  have rr:=(div_le_iff₀ (tp j)).mp hyp
  linarith only [rr]

theorem compact_max {r} (hr : 0<r) (τ σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η L eps : ℝ)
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
    let Gs:=StieltjesGram.gram r p (obs p x W) (fun j=>η*(τ j*σ j))
    let q:=Gs⁻¹ *ᵥ StieltjesGram.vec r z
    let Kz:=StieltjesGram.vec r z ⬝ᵥ q
    let d:=(den p).eval z
    let A:=d/Kz
    let pen:=(StieltjesGram.poly q).leadingCoeff^2*d/Kz^2
    0<pen ∧ IsGreatest {m : ℝ | ∃ μ θ,feasible τ σ x W η μ θ ∧ m=μ.real {z}} A ∧
    ∃ μ : Measure ℝ, timeAdmissible τ σ x W η μ ∧ μ.real {z}=A ∧
      ∀ (ν : Measure ℝ) (θ : ℝ),feasible τ σ x W η ν θ →
      ν.real {z}+θ*pen≤A ∧ (0<θ → ν.real {z}<A) ∧ (ν.real {z}=A ↔ θ=0 ∧ ν=μ) := by
  let p:=poles τ
  let b:=fun j=>τ j*σ j
  let d:=(den p).eval z
  let Gs:=StieltjesGram.gram r p (obs p x W) (fun j=>η*b j)
  let q:=Gs⁻¹ *ᵥ StieltjesGram.vec r z
  let Kz:=StieltjesGram.vec r z ⬝ᵥ q
  let A:=d/Kz
  let pen:=(StieltjesGram.poly q).leadingCoeff^2*d/Kz^2
  obtain ⟨pm,pn⟩:=pole_order τ hτ hτp
  obtain ⟨pp,cost⟩:=StieltjesCompact.exact_deficit hr p b x W z η L eps pm.injective pn hx hz hw hn
    (fun j=>mul_nonneg (hτp j).le (hσ j)) (hact.imp (fun j h=>mul_pos (hτp j) h)) hL hxl hzp hδ hη small small'
  obtain ⟨_,sol,_⟩:=time_max hr τ σ x W z η L eps hτ hτp hx hz hw hn hσ hact hL hxl hzp hδ hη small small'
  obtain ⟨_,_,_,μ,_,_,_,_,_,_,ok,atA,_,uniq,_⟩:=sol
  change μ.real {z}=A at atA
  have pe : 0<pen := pp
  letI := ok.1
  have incl : feasible τ σ x W η μ 0 := ⟨inferInstance, le_rfl,by simp,ok.2⟩
  have sharp (ν : Measure ℝ) (θ : ℝ) (fe : feasible τ σ x W η ν θ) :
      ν.real {z}+θ*pen≤A ∧ (0<θ → ν.real {z}<A) := by
    letI:=fe.1
    exact cost ν θ fe.2.1 fe.2.2.1 fe.2.2.2.1 (box τ σ hτp x W η ν fe.2.2.2.2)
  refine ⟨pe,⟨⟨μ,0,incl,atA.symm⟩,?_⟩,μ,ok,atA,?_⟩
  · rintro t ⟨ν,θ,fe,rfl⟩
    exact (le_add_of_nonneg_right (mul_nonneg fe.2.1 pe.le)).trans (sharp ν θ fe).1
  · intro ν θ fe
    obtain ⟨weak,strict⟩:=sharp ν θ fe
    refine ⟨weak,strict,⟨?_,?_⟩⟩
    · intro eqn
      have hn : θ=0 := le_antisymm (le_of_not_gt (fun hh=>(strict hh).ne eqn)) fe.2.1
      have hmass:=fe.2.2.1
      rw [hn,add_zero] at hmass
      have prob : IsProbabilityMeasure ν := ⟨(ENNReal.toReal_eq_one_iff _).mp hmass⟩
      exact ⟨hn,uniq ν ⟨prob,fe.2.2.2⟩ eqn⟩
    · rintro ⟨_,rfl⟩
      exact atA
end StieltjesTimeCompact