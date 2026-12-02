import ClusterCardinal

/-! MIT-licensed kinetic-rate-resolution v1.0.0 T2 jet, normalized pointwise remainder and Vandermonde estimates. -/
open Finset Set Polynomial ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterJets

def expJet {n : ℕ} (a c : Fin n → ℝ) (m : ℕ) (x : ℝ) :=
  ∑ i, (a i)^m * c i * Real.exp (a i*x)

theorem expJet_hasDerivAt {n : ℕ} (a c : Fin n → ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (expJet a c m) (expJet a c (m+1) x) x := by
  apply HasDerivAt.sum
  intro i _
  convert ((((hasDerivAt_id x).const_mul (a i)).exp).const_mul ((a i)^m*c i)) using 1
  simp [pow_succ,mul_comm,mul_left_comm,mul_assoc]

/-- Bound the moving-root exponential certificate by its monic polynomial square.
Only the coefficient envelope enters the explicit constant; no minimum spacing occurs. -/
theorem dual_pointwise_remainder {n r : ℕ} (hr : 0 < r) (a c : Fin n → ℝ)
    (v : Finset ℝ) (vc : v.card = r) {H : ℝ}
    (ha : ∀ i, |a i| * H ≤ 1) (hv : ∀ y ∈ v, |y| ≤ H)
    (hz : ∀ y ∈ v, expJet a c 0 y = 0) (hd : ∀ y ∈ v, expJet a c 1 y = 0)
    (hn : expJet a c (2*r) 0 = (2*r).factorial)
    (z : ℝ) (hzH : |z| ≤ H) :
    let P := (Lagrange.nodal v id).eval z
    let E := (∑ i, |a i^(2*r) * c i| * (2 * |a i|)) / (2*r).factorial
    |expJet a c 0 z - P^2| ≤ P^2 * E * H := by
  intro P E
  have hf : 0 < ((2*r).factorial : ℝ) := by positivity
  by_cases hm : z ∈ v
  · have hP : P = 0 := Lagrange.eval_nodal_at_node (v:=id) hm
    simp [hP,hz _ hm]
  · obtain ⟨y,hy,he⟩ := hermite_remainder hr (expJet a c)
      (fun m _ x => expJet_hasDerivAt a c m x) v vc hm (fun y h => abs_le.mp (hv y h)) (abs_le.mp hzH)
      0 (by simp; omega) (by simpa using hz) (by simpa using hd)
    have hdiff : |expJet a c (2*r) y - expJet a c (2*r) 0| ≤
        (∑ i, |a i^(2*r) * c i| * (2 * |a i|)) * H := by
      simp only [expJet,mul_zero,Real.exp_zero,mul_one, ← Finset.sum_sub_distrib, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hp : |a i*y| ≤ |a i| * H := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)
      have hρ := (Real.abs_exp_sub_one_le (hp.trans (ha i))).trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤2))
      rw [show a i^(2*r)*c i*Real.exp (a i*y) - a i^(2*r)*c i =
        (a i^(2*r)*c i)*(Real.exp (a i*y)-1) by ring, abs_mul, mul_assoc _ (2 * |a i|), mul_assoc 2]
      exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)
    simp only [Polynomial.eval_zero,sub_zero] at he
    change expJet a c 0 z = P^2 * expJet a c (2*r) y / _ at he
    rw [he, show P^2*expJet a c (2*r) y / (2*r).factorial - P^2 =
        P^2 * (expJet a c (2*r) y - (2*r).factorial) / (2*r).factorial by field_simp; ring,
        abs_div, abs_mul, abs_of_nonneg (sq_nonneg P), abs_of_pos hf, ← hn] 
    have hbound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (sq_nonneg P)) hf.le
    rw [hn] at hbound ⊢
    convert hbound using 1
    unfold E
    ring

def baseJet {M : ℕ} (a : Fin (M+1) → ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => a j^(i:ℕ)/(i:ℕ).factorial

def inverseJet {M : ℕ} (a : Fin (M+1) → ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => (Lagrange.basis Finset.univ a i).coeff j * (j:ℕ).factorial

theorem inverseJet_mul {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a) :
    inverseJet a * baseJet a = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  let p := Lagrange.basis Finset.univ a i
  have deg : p.natDegree < M+1 := by
    change (Lagrange.basis Finset.univ a i).natDegree < M+1
    rw [Lagrange.natDegree_basis ha.injOn (Finset.mem_univ _)]
    simp
  calc
    _ = ∑ k : Fin (M+1), p.coeff k * a j ^ (k:ℕ) := by
      apply Finset.sum_congr rfl
      intro k _
      change (p.coeff k * (k:ℕ).factorial)*(a j^(k:ℕ)/(k:ℕ).factorial) = _
      field_simp; ring
    _ = p.eval (a j) := by rw [Polynomial.eval_eq_sum_range' deg, ← Fin.sum_univ_eq_sum_range]
    _ = _ := by
      by_cases h : i = j
      · subst i
        simpa using Lagrange.eval_basis_self (s:=Finset.univ) ha.injOn (Finset.mem_univ j)
      · rw [if_neg h]
        exact Lagrange.eval_basis_of_ne (s:=Finset.univ) (v:=a) h (Finset.mem_univ j)

theorem baseJet_stability {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ‖x‖ ≤ L*‖(baseJet a).mulVec x‖ := by
  let B := inverseJet a
  let K := 1 + ∑ i, ∑ j, |B i j|
  have hK : 0 < K := by dsimp [K]; positivity
  have hpos : 0 < ((M+1:ℕ):ℝ) := by positivity
  refine ⟨((M+1:ℕ):ℝ)*K, mul_pos hpos hK,?_⟩
  intro x
  have hentry (i j : Fin (M+1)) : |B i j - (0 : Matrix _ _ ℝ) i j| ≤ K := by
    change |B i j - 0| ≤ _
    rw [sub_zero]
    have rj := Finset.single_le_sum (s:=Finset.univ) (f:=fun j' => |B i j'|) (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
    have ri := Finset.single_le_sum (s:=Finset.univ) (f:=fun i' => ∑ j', |B i' j'|) (fun i' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    dsimp only [K]
    linarith
  have h := matrix_perturb B 0 hK.le hentry ((baseJet a).mulVec x)
  simpa [B,Matrix.mulVec_mulVec,inverseJet_mul a ha] using h

theorem exponential_columns {r : ℕ} (hr : 0 < r) (a : Fin (2*r+1) → ℝ) :
    ∃ H₀ K : ℝ, 0 < H₀ ∧ 0 < K ∧ ∀ H, 0 < H → H ≤ H₀ →
    ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
    ∃ q : Fin (2*r+1) → Polynomial ℝ, (∀ j, (q j).natDegree < 2*r) ∧
      (∀ j y, y ∈ v → (q j).eval y = Real.exp (a j*y)) ∧
      (∀ j y, y ∈ v → (q j).derivative.eval y = a j*Real.exp (a j*y)) ∧
      ∀ j m, m < 2*r → |(q j).coeff m - a j^m / m.factorial| ≤ K*H := by
  let A := 1 + ∑ j, |a j|
  let B := 1 + ∑ j, |a j^(2*r)| * Real.exp 1
  have Apos : 0 < A := by dsimp [A]; positivity
  have Bpos : 0 < B := by dsimp [B]; positivity
  refine ⟨min (1/2) (1/A),2*B,lt_min (by norm_num) (one_div_pos.mpr Apos),by positivity,?_⟩
  intro H hH hsmall v vc hv
  have ha (j) : |a j| * H ≤ 1 := by
    have bound := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have ma : |a j| ≤ A := by dsimp only [A]; linarith
    have sz := (le_div_iff₀ Apos).mp (hsmall.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right ma hH.le]
  let f (j : Fin (2*r+1)) (m : ℕ) (x : ℝ) := (a j)^m * Real.exp (a j*x)
  have der (j m) (_ : m < 2*r) (x) : HasDerivAt (f j m) (f j (m+1) x) x := by
    convert ((((hasDerivAt_id x).const_mul (a j)).exp).const_mul ((a j)^m)) using 1
    simp [f,pow_succ,mul_comm,mul_left_comm,mul_assoc]
  choose q hd qv qd using fun j => exists_hermite_interpolant hr v vc (f j 0) (f j 1)
  refine ⟨q,hd,by simpa [f] using qv,by simpa [f] using qd,?_⟩
  intro j m hm
  have top (y : ℝ) (hy : y ∈ Icc (-H) H) : |f j (2*r) y| ≤ B := by
    have ah : a j*y ≤ 1 := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)).trans (ha j))
    have ba := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |a i^(2*r)| * Real.exp 1)
      (fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ j)
    dsimp [f]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |a j^(2*r)| * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ah) (abs_nonneg _)
      _ ≤ B := ba.trans (le_add_of_nonneg_left zero_le_one)
  have coeff := hermite_coeff_bound hr (f j) (der j) v vc hH.le Bpos.le hv top (q j) (hd j)
    (fun x hx => (qv j x hx).symm) (fun x hx => (qd j x hx).symm) m hm
  simp only [f,mul_zero,Real.exp_zero,mul_one] at coeff
  apply coeff.trans
  have h2 : 2*H ≤ 1 := by linarith [hsmall.trans (min_le_left _ _)]
  have ph := pow_le_of_le_one (show 0 ≤ 2*H by positivity) h2 (show 2*r-m ≠ 0 by omega)
  have m1 : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    _ ≤ (2*H)^(2*r-m)*B := div_le_self (by positivity) m1
    _ ≤ (2*H)*B := mul_le_mul_of_nonneg_right ph Bpos.le
    _ = _ := by ring


def movingMatrix {M : ℕ} (a : Fin (M+1) → ℝ) (q : Fin (M+1) → Polynomial ℝ) :
    Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => if (i:ℕ) = M then baseJet a i j else (q j).coeff i

end ClusterJets
