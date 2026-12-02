import ClusterCardinal

/-! MIT-licensed kinetic-rate-resolution v1.0.0 T2 polynomial-to-exponential transport lemmas. -/
open Finset Set Polynomial ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterReadings

/-- A degree-2r surrogate with exact top Taylor coefficient, exact reference readings
and an off-node error proportional to H P(x)^2, uniformly on the shrinking interval. -/
theorem reading_surrogate {r : ℕ} (hr : 0 < r) (a g : ℝ) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2*r ∧
        p.coeff (2*r) = a^(2*r)*g/(2*r).factorial ∧
        (∀ m, m ≤ 2*r → |p.coeff m - a^m*g/m.factorial| ≤ C*H) ∧
        (∀ y ∈ v, p.eval y = g*Real.exp (a*y)) ∧
        ∀ z, |z| ≤ H → |g*Real.exp (a*z)-p.eval z| ≤ C*H * ((Lagrange.nodal v id).eval z)^2 := by
  let F : ℝ := (2*r).factorial
  let t := a^(2*r)*g/F
  let B := |a^(2*r)*g| * Real.exp 1
  let C := 1 + 2*B + |t| * (2*F) + |t| * (2 * |a|)
  have Fp : 0 < F := by dsimp [F]; positivity
  have Bn : 0 ≤ B := by dsimp [B]; positivity
  have Cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,min (1/2) (1/(1 + |a|)),Cp,lt_min (by norm_num) (one_div_pos.mpr (by positivity)),?_⟩
  intro H hH hs v vc hv
  have ha : |a| * H ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + |a|)).mp (hs.trans (min_le_right _ _))
    nlinarith
  obtain ⟨q,dq,qv,qd,qr⟩ := exponential_hermite_uniform hr v vc g (-a) H (by simpa using ha) hv
  simp only [neg_neg] at qv qd qr
  let W := (Lagrange.nodal v id)^2
  let p := q + Polynomial.C t * W
  have hN : (Lagrange.nodal v id).Monic := Lagrange.nodal_monic
  have hW : W.Monic := hN.pow 2
  have dW : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have hm : W.coeff (2*r) = 1 := by rw [← dW,Polynomial.coeff_natDegree]; exact hW
  have hp : p.coeff (2*r) = t := by simp [p,Polynomial.coeff_C_mul,hm,Polynomial.coeff_eq_zero_of_natDegree_lt dq]
  refine ⟨p, (Polynomial.natDegree_add_le _ _).trans (max_le dq.le ((Polynomial.natDegree_C_mul_le _ _).trans dW.le)),hp,?_,?_,?_⟩
  · intro m hm'
    rcases eq_or_lt_of_le hm' with rfl | hm'
    · simpa [hp,t,F] using (mul_nonneg Cp.le hH.le)
    let f (j : ℕ) (x : ℝ) := a^j*g*Real.exp (a*x)
    have der (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
      convert ((((hasDerivAt_id x).const_mul a).exp).const_mul (a^j*g)) using 1
      simp [f,pow_succ,mul_comm,mul_assoc,mul_left_comm]
    have hh := hermite_coeff_bound hr f der v vc hH.le Bn hv (fun y hy => by
      dsimp only [f,B]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)).trans ha))
      q dq (by intro y hy; simpa [f] using (qv y hy).symm)
      (by intro y hy; simpa [f,mul_assoc] using (qd y hy).symm) m hm'
    simp only [f,mul_zero,Real.exp_zero,mul_one] at hh
    have pp := pow_le_of_le_one (show 0 ≤ 2*H by positivity) (show 2*H ≤ 1 by linarith [hs.trans (min_le_left _ _)]) (show 2*r-m ≠ 0 by omega)
    have fac : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have ub := (div_le_self (a:=(2*H)^(2*r-m)*B) (by positivity) fac).trans (mul_le_mul_of_nonneg_right pp Bn)
    have wb := (nodal_square_coeff hr hH.le v vc hv m hm').trans ((div_le_self (by positivity) fac).trans (mul_le_mul_of_nonneg_right pp Fp.le))
    calc
      _ = |(q.coeff m-a^m*g/m.factorial) + t*W.coeff m| := by rw [show p.coeff m=q.coeff m+t*W.coeff m by simp [p,Polynomial.coeff_C_mul]]; ring_nf
      _ ≤ |q.coeff m-a^m*g/m.factorial| + |t| * |W.coeff m| := by simpa only [abs_mul] using abs_add_le (q.coeff m-a^m*g/m.factorial) (t*W.coeff m)
      _ ≤ 2*H*B + |t| * (2*H*F) := add_le_add (hh.trans ub) (mul_le_mul_of_nonneg_left wb (abs_nonneg _))
      _ ≤ C*H := by dsimp only [C]; nlinarith [mul_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg a) hH.le)]
  · intro y hy
    have hz : (Lagrange.nodal v id).eval y = 0 := Lagrange.eval_nodal_at_node (v:=id) hy
    simp [p,W,hz,qv y hy]
  · intro z hz
    let P := (Lagrange.nodal v id).eval z
    have e := qr z hz
    change |g*Real.exp (a*z)-q.eval z-P^2*t| ≤ P^2 * |t| * (2 * |-a| *H) at e
    have pe : g*Real.exp (a*z)-p.eval z = g*Real.exp (a*z)-q.eval z-P^2*t := by simp [p,W,P]; ring
    rw [pe]
    apply e.trans
    rw [abs_neg]
    have Bt : |t| * (2 * |a|) ≤ C := by dsimp only [C]; nlinarith [mul_nonneg (abs_nonneg t) Fp.le]
    have Bth := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Bt hH.le) (sq_nonneg P)
    linarith

/-- Weighted evaluation on an arbitrary finite law of raw physical offsets. -/
def lawEval {n : ℕ} (w x : Fin n → ℝ) (f : ℝ → ℝ) := ∑ i, w i * f (x i)

theorem eval_by_raw_moments {n M : ℕ} (w x : Fin n → ℝ) (p : Polynomial ℝ) (hp : p.natDegree ≤ M) :
    lawEval w x (fun y => p.eval y) =
      ∑ m : Fin (M+1), p.coeff m * lawEval w x (fun y => y^(m:ℕ)) := by
  unfold lawEval
  calc
    _ = ∑ i, ∑ m : Fin (M+1), w i * (p.coeff m * (x i)^(m:ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < M+1 by omega), ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem polynomial_moment_transfer {n k M : ℕ} (u : Fin (M+1) → ℝ) {η : ℝ}
    (w x : Fin n → ℝ) (v y : Fin k → ℝ)
    (mom : ∀ m : Fin (M+1), lawEval v y (fun s => s^(m:ℕ)) - lawEval w x (fun s => s^(m:ℕ)) = η*u m)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ M) :
    lawEval v y (fun s => p.eval s) - lawEval w x (fun s => p.eval s) =
      η * ∑ m : Fin (M+1), p.coeff m * u m := by
  rw [eval_by_raw_moments _ _ p hp,eval_by_raw_moments _ _ p hp,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_sub, mom]
  ring

/-- All feasible quadrature readings obey their linearized kinetic shifts up to
O(ηH), with no smallest-weight or minimum-gap condition. -/
theorem raw_reading_transfer {r : ℕ} (hr : 0 < r) (a g U : ℝ) (hU : 0 ≤ U) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ (x w : Fin r → ℝ), Function.Injective x → (∀ i, |x i| ≤ H) →
      ∀ (k : ℕ) (y v : Fin k → ℝ), (∀ i, 0 ≤ v i) → (∀ i, |y i| ≤ H) →
      ∀ (η : ℝ) (u : Fin (2*r+1) → ℝ), 0 ≤ η → (∀ m, |u m| ≤ U) →
      (∀ m : Fin (2*r+1), lawEval v y (fun s => s^(m:ℕ)) - lawEval w x (fun s => s^(m:ℕ)) = η*u m) →
      |lawEval v y (fun s => g*Real.exp (a*s)) - lawEval w x (fun s => g*Real.exp (a*s)) -
        η*(∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m)| ≤ C*(η*H) := by
  classical
  obtain ⟨B,h,Bp,hp,approx⟩ := reading_surrogate hr a g
  let F : ℝ := (2*r).factorial
  let N : ℝ := ((2*r+1:ℕ):ℝ)
  let K := 1+F
  let C := 1+B*(N*(K*U))+N*(B*U)
  have Fp : 0 < F := by dsimp [F]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have Kp : 0 < K := by dsimp [K]; positivity
  have Cp : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,min h (1/2),Cp,lt_min hp (by norm_num),?_⟩
  intro H hH hsmall x w hx hv k y v hpos hy η u hη hu mom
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
  let f (s : ℝ) := g*Real.exp (a*s)
  have er : |lawEval v y f - lawEval v y (fun s => p.eval s)| ≤ B*H * lawEval v y (fun s => W.eval s) := by
    unfold lawEval
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hpos i)]
    have o := mul_le_mul_of_nonneg_left (off (y i) (hy i)) (hpos i)
    simpa [W,f,mul_assoc,mul_comm,mul_left_comm] using o
  have ref : lawEval w x f = lawEval w x (fun s => p.eval s) := by
    unfold lawEval
    exact Finset.sum_congr rfl (fun i _ => congrArg (w i * ·) (values _ (nod i)).symm)
  have sc : |(∑ m : Fin (2*r+1), p.coeff m*u m) - ∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m| ≤ N * (B*H*U) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (2*r+1), B*H*U := Finset.sum_le_sum (fun m _ => by
        rw [← sub_mul,abs_mul]
        exact mul_le_mul (coeff m (by have := m.isLt; omega)) (hu m) (abs_nonneg _) (mul_nonneg Bp.le hH.le))
      _ = _ := by simp [N]
  let T := ∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m
  let S := ∑ m : Fin (2*r+1), p.coeff m*u m
  change |lawEval v y f - lawEval w x f - η*T| ≤ C*(η*H)
  have pm := polynomial_moment_transfer u w x v y mom p dp
  change _ = η*S at pm
  rw [ref, show lawEval v y f-lawEval w x (fun s => p.eval s)-η*T =
    (lawEval v y f-lawEval v y (fun s => p.eval s))+η*(S-T) by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hη]
  have e1 := er.trans (mul_le_mul_of_nonneg_left energy (mul_nonneg Bp.le hH.le))
  have e2 := mul_le_mul_of_nonneg_left sc hη
  apply (add_le_add e1 e2).trans
  dsimp only [C]
  nlinarith [mul_nonneg hη hH.le]



end ClusterReadings
