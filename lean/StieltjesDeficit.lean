import StieltjesEndpoint
open Polynomial Finset MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
namespace StieltjesDeficit
open StieltjesMoments StieltjesGram StieltjesEndpoint
/-- Exact positive deficit for mass at infinity, in physical probability units. -/
theorem deficit_inverse {r : ℕ} (p Y err : Fin (2*r) → ℝ)
    (hi : Function.Injective p) (hn : ∀ i, p i < 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (hb : ∀ i, |reading (p i) μ - Y i| ≤ err i)
    (z τ : ℝ) (sum1 : μ.real univ+τ=1) (hz : 0 ≤ z) (hg : IsUnit (gram r p Y err).det)
    (hv : 0 < vec r z ⬝ᵥ ((gram r p Y err)⁻¹ *ᵥ vec r z)) :
    let c:=(gram r p Y err)⁻¹ *ᵥ vec r z
    let K:=vec r z ⬝ᵥ c
    μ.real {z}+τ*(constantPart p ((poly c)^2)*(den p).eval z/K^2) ≤ (den p).eval z/K := by
  let G := gram r p Y err
  let c := G⁻¹ *ᵥ vec r z
  let K := vec r z ⬝ᵥ c
  have eqg : G *ᵥ c = vec r z := by
    dsimp [c]; rw [mulVec_mulVec,G.mul_nonsing_inv hg,one_mulVec]
  have deg := natDegree_pow_le_of_le 2 (deg_poly c)
  have cert := atom_with_infinity p hi hn (poly c) deg μ hs Y err hb z τ sum1
  have energy := quadratic p Y err c
  rw [corner_nodes hi hn _ _ _ deg] at cert
  simp only [eval_poly,eval_pow] at cert
  have vK : c ⬝ᵥ vec r z = K := dotProduct_comm _ _
  change c ⬝ᵥ (G *ᵥ c) = _ at energy
  rw [eqg,vK] at energy
  rw [vK,show (c ⬝ᵥ vec r 0)^2 / (den p).eval 0 = ((den p).eval 0)⁻¹*(c ⬝ᵥ vec r 0)^2 by ring,← energy] at cert
  have dpos : 0 < (den p).eval z := by
    simp only [den,Lagrange.eval_nodal]
    exact prod_pos (fun i _ => sub_pos.mpr ((hn i).trans_le hz))
  change 0 < K at hv
  let a:=constantPart p ((poly c)^2)
  let d:=(den p).eval z
  change μ.real {z}*(K^2/d)+τ*a≤K at cert
  change μ.real {z}+τ*(a*d/K^2)≤d/K
  have d0 : 0<d := dpos
  have cp := (mul_le_mul_iff_of_pos_right d0).mpr cert
  field_simp [d0.ne'] at cp
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hv)).mp
  rw [show d/K*K^2=d*K by field_simp; ring]
  have hcan : (μ.real {z}+τ*(a*d/K^2))*K^2=μ.real {z}*K^2+τ*a*d := by field_simp; ring
  rw [hcan]; nlinarith only [cp]

end StieltjesDeficit