import KernelSurrogate
/-! Adapted from the project's MIT-licensed polynomial moment transfer; the
arbitrary C^M channel carries its actual modulus, including non-Lipschitz moduli. -/
open Finset Set Polynomial ClusterCardinal ClusterReadings
open scoped BigOperators
noncomputable section
namespace KernelTransfer
theorem raw_reading_transfer {r : ℕ} (hr : 0 < r) (g : ℕ→ℝ→ℝ) (R Z U : ℝ) (rp : 0<R) (zp : 0≤Z) (hU : 0 ≤ U)
    (dg : KernelMoving.chain (2*r) g R) (gb : ∀y∈Icc (-R) R,|g (2*r) y|≤Z) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ (x w : Fin r → ℝ), Function.Injective x → (∀ i, |x i| ≤ H) →
      ∀ (k : ℕ) (y v : Fin k → ℝ), (∀ i, 0 ≤ v i) → (∀ i, |y i| ≤ H) →
      ∀ (η : ℝ) (u : Fin (2*r+1) → ℝ), 0 ≤ η → (∀ m, |u m| ≤ U) →
      (∀ m : Fin (2*r+1), lawEval v y (fun s => s^(m:ℕ)) - lawEval w x (fun s => s^(m:ℕ)) = η*u m) →
      ∀ω : ℝ, (∀s,|s|≤H → |g (2*r) s-g (2*r) 0|≤ω) →
      |lawEval v y (g 0) - lawEval w x (g 0) -
        η*(∑ m : Fin (2*r+1), (g m.val 0/(m:ℕ).factorial)*u m)| ≤ C*(η*(H+ω)) := by
  classical
  obtain ⟨B,h,Bp,hp,approx⟩ := KernelSurrogate.surrogate hr g R Z rp zp dg gb
  let F : ℝ := (2*r).factorial
  let N : ℝ := ((2*r+1:ℕ):ℝ)
  let K := 1+F
  let C := 1+N*(K*U)+N*(B*U)
  have Fp : 0 < F := by dsimp [F]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have Kp : 0 < K := by dsimp [K]; positivity
  have Cp : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,min h (1/2),Cp,lt_min hp (by norm_num),?_⟩
  intro H hH hsmall x w hx hv k y v hpos hy η u hη hu mom ω modg
  have ωn : 0≤ω := (abs_nonneg _).trans (modg 0 (by simpa using hH.le))
  let V := Finset.univ.image x
  have vc : V.card = r := by simp [V,Finset.card_image_of_injective _ hx]
  have vx : ∀ z ∈ V, |z| ≤ H := by
    rintro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hv i
  have nod (i : Fin r) : x i ∈ V := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨p,dp,_,coeff,values,off⟩ := approx H hH (hsmall.trans (min_le_left _ _)) V vc vx
  let W := (Lagrange.nodal V id)^2
  have hN : (Lagrange.nodal V id).Monic := Lagrange.nodal_monic
  have Wm : W.Monic := hN.pow 2
  have Wd : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have Wzero (i : Fin r) : W.eval (x i) = 0 := by
    have z : (Lagrange.nodal V id).eval (x i) = 0 := Lagrange.eval_nodal_at_node (v:=id) (nod i)
    simp [W,z]
  have wh (m : Fin (2*r+1)) : |W.coeff m| ≤ K := by
    by_cases hm : (m:ℕ) = 2*r
    · rw [hm,← Wd,Polynomial.coeff_natDegree,show W.leadingCoeff=1 from Wm,abs_one]
      dsimp only [K]; linarith
    · have lt : (m:ℕ) < 2*r := by have := m.isLt; omega
      have c := nodal_square_coeff hr hH.le V vc vx m lt
      have po := pow_le_one₀ (n:=2*r-(m:ℕ)) (show 0 ≤ 2*H by positivity) (show 2*H ≤ 1 by linarith [hsmall.trans (min_le_right _ _)])
      have ff : 1 ≤ ((m:ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m:ℕ)
      apply c.trans
      exact (div_le_self (by positivity) ff).trans ((mul_le_of_le_one_left Fp.le po).trans (le_add_of_nonneg_left zero_le_one))
  have wm := polynomial_moment_transfer u w x v y mom W Wd.le
  have refzero : lawEval w x (fun s => W.eval s) = 0 := by simp [lawEval,Wzero]
  rw [refzero,sub_zero] at wm
  have energy : lawEval v y (fun s => W.eval s) ≤ η*(N*(K*U)) := by
    rw [wm]
    apply mul_le_mul_of_nonneg_left _ hη
    calc
      _ ≤ ∑ _ : Fin (2*r+1), K*U := Finset.sum_le_sum (fun m _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (wh m) (hu m) (abs_nonneg _) Kp.le))
      _ = _ := by simp [N]
  let f:=g 0
  have er : |lawEval v y f - lawEval v y (fun s => p.eval s)| ≤ ω * lawEval v y (fun s => W.eval s) := by
    unfold lawEval
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hpos i)]
    have o := mul_le_mul_of_nonneg_left (off ω modg (y i) (hy i)) (hpos i)
    simpa [W,f,mul_assoc,mul_comm,mul_left_comm] using o
  have ref : lawEval w x f = lawEval w x (fun s => p.eval s) := by
    unfold lawEval
    exact Finset.sum_congr rfl (fun i _ => congrArg (w i * ·) (values _ (nod i)).symm)
  have sc : |(∑ m : Fin (2*r+1), p.coeff m*u m) - ∑ m : Fin (2*r+1), (g m.val 0/(m:ℕ).factorial)*u m| ≤ N * (B*H*U) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (2*r+1), B*H*U := Finset.sum_le_sum (fun m _ => by
        rw [← sub_mul,abs_mul]
        exact mul_le_mul (coeff m (by have := m.isLt; omega)) (hu m) (abs_nonneg _) (mul_nonneg Bp.le hH.le))
      _ = _ := by simp [N]
  let T := ∑ m : Fin (2*r+1), (g m.val 0/(m:ℕ).factorial)*u m
  let S := ∑ m : Fin (2*r+1), p.coeff m*u m
  change |lawEval v y f - lawEval w x f - η*T| ≤ C*(η*(H+ω))
  have pm := polynomial_moment_transfer u w x v y mom p dp
  change _ = η*S at pm
  rw [ref, show lawEval v y f-lawEval w x (fun s => p.eval s)-η*T =
    (lawEval v y f-lawEval v y (fun s => p.eval s))+η*(S-T) by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hη]
  have e1 := er.trans (mul_le_mul_of_nonneg_left energy ωn)
  have e2 := mul_le_mul_of_nonneg_left sc hη
  apply (add_le_add e1 e2).trans
  dsimp only [C]
  have q1 : 0≤N*(K*U) := by positivity
  have q2 : 0≤N*(B*U) := by positivity
  nlinarith only [mul_nonneg hη hH.le,mul_nonneg hη ωn,mul_nonneg (mul_nonneg hη hH.le) q1,
    mul_nonneg (mul_nonneg hη ωn) q2]



end KernelTransfer