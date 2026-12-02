import StieltjesMoments
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators

open Polynomial Matrix MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace StieltjesGram
open StieltjesMoments

def vec (r : ℕ) (x : ℝ) : Fin (r+1) → ℝ := fun i => x^i.val
def poly {r : ℕ} (c : Fin (r+1) → ℝ) : ℝ[X] := ∑ i, C (c i)*X^i.val

theorem eval_poly {r : ℕ} (c : Fin (r+1) → ℝ) (x : ℝ) :
    (poly c).eval x = c ⬝ᵥ vec r x := by
  simp [poly,vec,dotProduct,eval_finset_sum]

theorem deg_poly {r : ℕ} (c : Fin (r+1) → ℝ) : (poly c).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt))

def coeff {m : ℕ} (p Y err : Fin m → ℝ) (i : Fin m) :=
  weight p i * (Y i - (0 - p i)⁻¹) + |weight p i| *err i

/-- Evaluate the constant part by sampling the partial-fraction identity at 0. -/
theorem corner_nodes {m : ℕ} {p : Fin m → ℝ} (hi : Function.Injective p)
    (hn : ∀ i, p i < 0) (Y err : Fin m → ℝ) (f : ℝ[X]) (hf : f.natDegree ≤ m) :
    corner p Y err f = f.eval 0/(den p).eval 0 + ∑ i, coeff p Y err i * f.eval (p i) := by
  rw [pole_expansion p hi f hf (fun i => (hn i).ne')]
  unfold corner
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold coeff
  ring

def gram {m : ℕ} (r : ℕ) (p Y err : Fin m → ℝ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun i j => ((den p).eval 0)⁻¹ * (vec r 0 i * vec r 0 j) +
    ∑ l, coeff p Y err l * (vec r (p l) i * vec r (p l) j)

theorem quadratic {r m : ℕ} (p Y err : Fin m → ℝ) (c : Fin (r+1) → ℝ) :
    c ⬝ᵥ (gram r p Y err *ᵥ c) =
    ((den p).eval 0)⁻¹*(c ⬝ᵥ vec r 0)^2 +
      ∑ l, coeff p Y err l * (c ⬝ᵥ vec r (p l))^2 := by
  let entry (s : ℝ) (v : Fin (r+1) → ℝ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
    Matrix.of fun i j => s*(v i*v j)
  have rankone (s : ℝ) (v : Fin (r+1) → ℝ) :
      c ⬝ᵥ (entry s v *ᵥ c) = s*(c ⬝ᵥ v)^2 := by
    have mv : entry s v *ᵥ c = fun i => (s*v i)*(c ⬝ᵥ v) := by
      funext i
      simp only [Matrix.mulVec,entry,Matrix.of_apply,dotProduct,Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [mv]
    change (∑ i, c i * (s * v i * (c ⬝ᵥ v))) = _
    calc
      _ = ∑ i, (s*(c ⬝ᵥ v)) * (c i * v i) := by apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [← Finset.mul_sum]; change s*(c ⬝ᵥ v)*(c ⬝ᵥ v) = _; ring
  have mat : gram r p Y err = entry ((den p).eval 0)⁻¹ (vec r 0) +
      ∑ l, entry (coeff p Y err l) (vec r (p l)) := by
    ext i j
    simp [gram,entry,Matrix.sum_apply]
  rw [mat,add_mulVec,dotProduct_add,rankone]
  congr 1
  generalize (Finset.univ : Finset (Fin m)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,add_mulVec,dotProduct_add,rankone,ih]

/-- Inverse-Gram bound over *all* physical laws and arbitrary error widths
when the Gram determinant is a unit and the query leverage is positive. -/
theorem atom_inverse {r : ℕ} (p Y err : Fin (2*r) → ℝ)
    (hi : Function.Injective p) (hn : ∀ i, p i < 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (hb : ∀ i, |reading (p i) μ - Y i| ≤ err i)
    (z : ℝ) (hz : 0 ≤ z) (hg : IsUnit (gram r p Y err).det)
    (hv : 0 < vec r z ⬝ᵥ ((gram r p Y err)⁻¹ *ᵥ vec r z)) :
    μ.real {z} ≤ (den p).eval z / (vec r z ⬝ᵥ ((gram r p Y err)⁻¹ *ᵥ vec r z)) := by
  let G := gram r p Y err
  let c := G⁻¹ *ᵥ vec r z
  let K := vec r z ⬝ᵥ c
  have eqg : G *ᵥ c = vec r z := by
    dsimp [c]; rw [mulVec_mulVec,G.mul_nonsing_inv hg,one_mulVec]
  have deg := natDegree_pow_le_of_le 2 (deg_poly c)
  have cert := atom_corner p hi hn (poly c) deg μ hs Y err hb z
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
  change μ.real {z} ≤ (den p).eval z / K
  apply (le_div_iff₀ hv).mpr
  have aux : μ.real {z} * K^2 ≤ K*(den p).eval z := by
    apply (div_le_iff₀ dpos).mp
    convert cert using 1; ring
  apply (mul_le_mul_iff_of_pos_left hv).mp
  nlinarith only [aux]

end StieltjesGram
