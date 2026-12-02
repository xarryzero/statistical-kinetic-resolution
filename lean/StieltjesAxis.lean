import StieltjesAddedPoint
open Polynomial Finset MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
namespace StieltjesAxis
open StieltjesAddedPoint StieltjesDesign StieltjesTimeCompact StieltjesMoments StieltjesPerturbRaw

def signal (t : ℝ) : Axis→ℝ := Sum.elim (fun x : ℝ=>(1+t*x)⁻¹) (fun _=>0)

def admissible {r m} (t σ : Fin m→ℝ) (x w : Fin r→ℝ) (η : ℝ) (μ : Measure Axis) :=
    IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, Sum.elim (fun x : ℝ=>0≤x) (fun _ : Unit=>True) s) ∧
      ∀j,|(∫s,signal (t j) s ∂μ)-baseline x w (t j)|≤η*σ j

theorem pair {r m} (t σ : Fin m→ℝ) (x w : Fin r→ℝ) (η : ℝ) (μ : Measure Axis)
    (h : admissible t σ x w η μ) : feasible t σ x w η (finite μ) (tail μ) := by
  letI:=h.1
  refine ⟨inferInstance,measureReal_nonneg,total μ,physical_support μ h.2.1,?_⟩
  intro j
  simpa only [signal,expectation,measurement] using h.2.2 j

theorem lift {r m} (t σ : Fin m→ℝ) (x w : Fin r→ℝ) (η : ℝ) (μ : Measure ℝ)
    (h : timeAdmissible t σ x w η μ) : admissible t σ x w η (μ.map incl) := by
  letI:=h.1
  refine ⟨isProbabilityMeasure_map emb.measurable.aemeasurable,emb.ae_map_iff.mpr h.2.1,?_⟩
  intro j
  rw [emb.integral_map]
  exact h.2.2 j

theorem added_point_max {r} (hr : 0<r) (τ σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η L eps : ℝ)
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
    0<pen ∧ IsGreatest {m : ℝ | ∃ μ : Measure Axis,admissible τ σ x W η μ ∧ m=μ.real {incl z}} A ∧
    ∃ν : Measure ℝ, timeAdmissible τ σ x W η ν ∧ ν.real {z}=A ∧
      ∀μ : Measure Axis,admissible τ σ x W η μ →
        μ.real {incl z}+μ.real {atInf}*pen≤A ∧ (0<μ.real {atInf} → μ.real {incl z}<A) ∧
        (μ.real {incl z}=A ↔ μ=ν.map incl) := by
  obtain ⟨pp,_,ν,fe,eq,un⟩:=compact_max hr τ σ x W z η L eps hτ hτp hx hz hw hn hσ hact hL hxl hzp hδ hη small small'
  have good:=lift τ σ x W η ν fe
  have mass : (ν.map incl).real {incl z}=ν.real {z} := by
    rw [←at_point,show finite (ν.map incl)=ν from emb.comap_map ν]
  refine ⟨pp,⟨⟨ν.map incl,good,(mass.trans eq).symm⟩,?_⟩,ν,fe,eq,?_⟩
  · rintro a ⟨μ,valid,rfl⟩
    obtain ⟨bound,_,_⟩:=un (finite μ) (tail μ) (pair τ σ x W η μ valid)
    rw [←at_point]
    exact (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg pp.le)).trans bound
  · intro μ valid
    letI:=valid.1
    obtain ⟨bound,lt,iff⟩:=un (finite μ) (tail μ) (pair τ σ x W η μ valid)
    rw [←at_point]
    refine ⟨bound,lt,⟨fun h=>?_,fun eq'=>?_⟩⟩
    · obtain ⟨t0,idn⟩:=iff.mp h
      exact (no_infinity μ t0).trans (congrArg (Measure.map incl) idn)
    · rw [eq',show finite (ν.map incl)=ν from emb.comap_map ν]
      exact eq

end StieltjesAxis