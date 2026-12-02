import StieltjesDeficit
open Polynomial Finset MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
namespace StieltjesCompact
open StieltjesMoments StieltjesDeficit StieltjesPerturbRaw StieltjesPerturbMatrix StieltjesPhysical

/-- Endpoint coefficient at fixed physical data. All positive infinity mass
reduces the sharp finite-site bound by the displayed positive linear penalty. -/
theorem exact_deficit {r} (hr : 0<r) (p σ : Fin (2*r)→ℝ) (x W : Fin r→ℝ) (z η L eps : ℝ)
    (hpi : Function.Injective p) (hp : ∀ j,p j<0) (hx : Function.Injective x)
    (hz : ∀ i,z≠x i) (hw : ∀ i,0<W i) (hn : ∑ i,W i=1)
    (hσ : ∀ j,0≤σ j) (hact : ∃ j,0<σ j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hzp : 0<z) (hδ : ∀ i,|ClusterGram.scale x (tilt p x W) z i|≤eps) (hη : 0<η)
    (small : let t:=StieltjesPerturbPole.t p (poleWidth p σ) x (tilt p x W) z η
       2*(StieltjesPerturb.F t)^2*(2+t)*(r*(eps/L)^2)<((1-StieltjesPerturb.F t)/2)^2)
    (small' : let t:=StieltjesPerturbPole.t p (poleWidth p σ) x (tilt p x W) z η
       r*eps*Real.sqrt t < L*((1-StieltjesPerturb.F t)/2)) :
    let Gs:=StieltjesGram.gram r p (obs p x W) (fun j=>η*σ j)
    let q:=Gs⁻¹ *ᵥ StieltjesGram.vec r z
    let Kz:=StieltjesGram.vec r z ⬝ᵥ q
    let d:=(den p).eval z
    let A:=d/Kz
    let pen:=(StieltjesGram.poly q).leadingCoeff^2*d/Kz^2
    0<pen ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ), 0≤τ → μ.real univ+τ=1 →
      (∀ᵐ y ∂μ,0≤y) → (∀ j,|reading (p j) μ-obs p x W j|≤η*σ j) →
      μ.real {z}+τ*pen≤A ∧ (0<τ → μ.real {z}<A) := by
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
  have Graw:=gram_eq p σ x W η hpi hp (fun i j=>(sep j i).symm) hn
  change StieltjesGram.gram _ _ _ _=M at Graw
  have Dp:=StieltjesLift.den_pos hp hzp.le
  obtain ⟨equal,ep⟩:=StieltjesEndpoint.endpoint_value hr p Q degreeQ
  have posc : 0<Q.leadingCoeff^2 := equal ▸ ep
  let pen:=Q.leadingCoeff^2*(den p).eval z/k^2
  have pp : 0<pen := div_pos (mul_pos posc Dp) (sq_pos_of_pos hK)
  dsimp only; rw [Graw]
  refine ⟨pp,?_⟩
  intro μ inst τ nn1 total sup box
  have diff:=deficit_inverse p (obs p x W) (fun j=>η*σ j) hpi hp μ sup box z τ total hzp.le
    (by rwa [Graw]) (by rw [Graw]; exact hK)
  dsimp only at diff; rw [Graw] at diff
  change μ.real {z}+τ*(constantPart p (Q^2)*(den p).eval z/k^2)≤(den p).eval z/k at diff
  rw [equal] at diff
  refine ⟨diff,?_⟩
  intro τp
  change μ.real {z}+τ*pen≤(den p).eval z/k at diff
  change μ.real {z}<(den p).eval z/k
  linarith only [diff,mul_pos τp pp]

end StieltjesCompact