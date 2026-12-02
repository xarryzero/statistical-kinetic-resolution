import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selected MIT-licensed proofs from Kaizhe Zhang, kinetic-rate-resolution v1.0.0, T3.lean. Namespaces adapted for this private collaboration. -/
open Set MeasureTheory Polynomial Finset
open scoped BigOperators
noncomputable section
namespace ClusterFactorBounds

def rootPoly : List ℝ → ℝ[X]
  | [] => 1
  | t::ts => rootPoly ts * (C t - X)

theorem rootPolyAppend (us vs : List ℝ) :
    rootPoly (us++vs) = rootPoly us * rootPoly vs := by
  induction us with
  | nil => simp [rootPoly]
  | cons t ts ih => simp [rootPoly, ih, mul_right_comm]

theorem rootCoeffBound (ts : List ℝ) (hh : ∀ t ∈ ts, |t| ≤ 1) (j : ℕ) :
    |(rootPoly ts).coeff j| ≤ (2 : ℝ)^ts.length := by
  induction ts generalizing j with
  | nil => cases j <;> simp [rootPoly,Polynomial.coeff_one]
  | cons t ts ih =>
    have ht := hh _ (List.mem_cons_self ..)
    have ht' (u : ℝ) (hu : u ∈ ts) := hh u (List.mem_cons_of_mem _ hu)
    have h1 (j : ℕ) : |(rootPoly ts).coeff j * t| ≤ (2:ℝ)^ts.length := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by simpa using ih ht' j)
    cases j with
    | zero =>
      simp only [rootPoly,mul_sub, coeff_sub, coeff_mul_C,coeff_mul_X_zero,sub_zero,
        List.length_cons,pow_succ]
      nlinarith [h1 0, (pow_pos (by norm_num : (0:ℝ)<2) ts.length)]
    | succ j =>
      simp only [rootPoly,mul_sub,coeff_sub,coeff_mul_C, coeff_mul_X, List.length_cons,pow_succ]
      exact (abs_sub _ _).trans (by linarith only [h1 (j+1), ih ht' j])

theorem rootProdFactors (ts : List ℝ) :
    rootPoly ts = (ts.map (fun t => (C t-X : ℝ[X]))).prod := by
  induction ts with
  | nil => simp [rootPoly]
  | cons t ts ih => simp [rootPoly,ih,mul_comm]

theorem monicFactorList {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, (X-C (x i) : ℝ[X])) =
      (-1:ℝ[X])^s.card * rootPoly (s.toList.map x) := by
  classical
  simp only [rootProdFactors, List.map_map, Function.comp_def, Finset.prod_map_toList]
  calc _ = ∏ i ∈ s, ((-1:ℝ[X]) * (C (x i)-X)) := by
             apply prod_congr rfl
             intro i _
             ring
       _ = _ := by rw [prod_mul_distrib]; simp

def blockSize {r : ℕ} (x : Fin r → ℝ) (s : ℝ) := Real.sqrt ((∑ i, (x i)^2) + s^2)

theorem blockSizeBounds {r : ℕ} (x : Fin r → ℝ) (s : ℝ) :
    (blockSize x s)^2 = (∑ i, (x i)^2)+s^2 ∧ |s| ≤ blockSize x s ∧
    ∀ i, |x i| ≤ blockSize x s := by
  have hn : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ blockSize x s := Real.sqrt_nonneg _
  have he : (blockSize x s)^2 = (∑ i, (x i)^2)+s^2 := Real.sq_sqrt (add_nonneg hn (sq_nonneg _))
  refine ⟨he,?_,?_⟩
  · exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by rw [sq_abs,he]; linarith)
  · intro i
    have hi : (x i)^2 ≤ ∑ j, (x j)^2 := single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by rw [sq_abs,he]; linarith [sq_nonneg s])

theorem rowSumBound {r : ℕ} (f : Fin r → ℝ) (D : ℝ) (h : ∀ i, |f i| ≤ D) :
    |∑ i, f i| ≤ r*D := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_sum (s:=univ) (f:=fun i => |f i|) (g:=fun _ => D) (fun i _ => h i))

end ClusterFactorBounds
