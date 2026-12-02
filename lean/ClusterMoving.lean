import ClusterJets

/-! Move a prescribed many-channel dual witness onto arbitrary colliding
double nodes by a small correction confined to a fixed unisolvent subgrid. -/
open Finset Set Polynomial ClusterCardinal ClusterJets
open scoped BigOperators
noncomputable section
namespace ClusterMoving

theorem smallInverse {m : ℕ} (A₀ A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {L e : ℝ}
    (hL : 0≤L) (hs : L*e≤1/2) (base : ∀ x, ‖x‖≤L*‖A₀ x‖)
    (pert : ∀x, ‖A₀ x-A x‖≤e*‖x‖) (rhs : Fin m→ℝ) :
    ∃ x, A x=rhs ∧ ‖x‖≤2*L*‖rhs‖ := by
  have co (x : Fin m→ℝ) : ‖x‖≤2*L*‖A x‖ := by
    have tr : ‖A₀ x‖ ≤ ‖A₀ x - A x‖ + ‖A x‖ := by simpa using norm_add_le (A₀ x-A x) (A x)
    have s := (base x).trans (mul_le_mul_of_nonneg_left (tr.trans (add_le_add_right (pert x) _)) hL)
    nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
  have inj : Function.Injective A := by
    intro x y e
    have h := co (x-y)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj rhs
  exact ⟨x,hx,hx ▸ co x⟩

/-- The added subgrid coefficients have norm O(H), its order-2r Taylor
coefficient is exactly zero, and the corrected full witness has exact
double contacts at any r distinct prescribed nodes. -/
theorem moveWitness {n r : ℕ} (hr : 0<r) (a c : Fin n→ℝ) (s : Fin (2*r+1)→ℝ)
    (si : Function.Injective s) (jets : ∀m<2*r, expJet a c m 0=0) :
    ∃ K H₀ : ℝ, 0<K ∧ 0<H₀ ∧ ∀ (H : ℝ), 0<H → H≤H₀ →
    ∀ V : Finset ℝ, V.card=r → (∀x∈V, |x|≤H) →
    ∃ b : Fin (2*r+1)→ℝ, ‖b‖≤K*H ∧
      (∀y∈V, expJet a c 0 y + expJet s b 0 y=0) ∧
      (∀y∈V, expJet a c 1 y + expJet s b 1 y=0) ∧
      expJet s b (2*r) 0=0 := by
  classical
  obtain ⟨L,lp,linv⟩ := baseJet_stability s si
  obtain ⟨h,K,hp,kp,cols⟩ := exponential_columns hr s
  let N : ℝ := ((2*r+1 : ℕ):ℝ)
  let B := 1+∑i,(|a i^(2*r)*c i| * Real.exp |a i|)
  have bp : 0<B := by dsimp [B]; positivity
  have LNK : 0<2*L*(N*K) := by dsimp [N]; positivity
  refine ⟨4*L*B,min h (min (1/2) (1/(2*L*(N*K)))),by positivity,
    lt_min hp (lt_min (by norm_num) (one_div_pos.mpr LNK)),?_⟩
  intro H hH hs V vc hv
  obtain ⟨q,dq,qv,qd,qe⟩ := cols H hH (hs.trans (min_le_left _ _)) V vc hv
  obtain ⟨f,df,fv,fd⟩ := exists_hermite_interpolant hr V vc (expJet a c 0) (expJet a c 1)
  have tiny : 2*H≤1 := by linarith [hs.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have rhsB (m : ℕ) (hm : m<2*r) : |f.coeff m|≤2*H*B := by
    have bound (y : ℝ) (hy : y∈Icc (-H) H) : |expJet a c (2*r) y|≤ B := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (show ∑i,|a i^(2*r)*c i| * Real.exp |a i| ≤ B by dsimp [B]; linarith)
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have hy1 : |y|≤1 := (abs_le.mpr hy).trans (by linarith)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy1)
    have cb := hermite_coeff_bound hr (expJet a c) (fun j _ y => expJet_hasDerivAt a c j y)
      V vc hH.le bp.le hv bound f df (fun y h => (fv y h).symm) (fun y h => (fd y h).symm) m hm
    rw [jets m hm,zero_div,sub_zero] at cb
    have fac : 1≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact cb.trans ((div_le_self (by positivity) fac).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (by positivity) tiny (by omega)) bp.le))
  let rhs (i : Fin (2*r+1)) : ℝ := if i.val=2*r then 0 else -f.coeff i.val
  have rb : ‖rhs‖≤2*H*B := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [rhs,Real.norm_eq_abs]
    split
    · simp [mul_nonneg (by positivity : 0≤2*H) bp.le]
    · simpa using rhsB i (by have := i.isLt; omega)
  have entry (i j : Fin (2*r+1)) : |baseJet s i j-movingMatrix s q i j|≤K*H := by
    by_cases hi : i.val=2*r
    · simp [movingMatrix,hi,mul_nonneg kp.le hH.le]
    · rw [movingMatrix,if_neg hi,abs_sub_comm]; exact qe j i (by have := i.isLt; omega)
  have small := (le_div_iff₀ LNK).mp (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b,eqn,bb⟩ := smallInverse (baseJet s).mulVecLin (movingMatrix s q).mulVecLin lp.le
    (e:=N*(K*H)) (by nlinarith only [small]) linv (fun x =>
      matrix_perturb _ _ (mul_nonneg kp.le hH.le) entry x) rhs
  have bk : ‖b‖≤4*L*B*H := bb.trans (by nlinarith only [mul_le_mul_of_nonneg_left rb (show 0≤2*L by positivity)])
  let Q := ∑j,C (b j)*q j
  have poly : Q= -f := by
    ext m
    by_cases hm : m<2*r
    · let i : Fin (2*r+1) := ⟨m,by omega⟩
      have row := congrFun eqn i
      simpa [Q,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Matrix.mulVec,dotProduct,
        movingMatrix,rhs,i,hm.ne,show m≠r*2 by omega,mul_comm] using row
    · simp [Q,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,coeff_eq_zero_of_natDegree_lt
        (df.trans_le (le_of_not_gt hm)),fun j=>coeff_eq_zero_of_natDegree_lt ((dq j).trans_le (le_of_not_gt hm))]
  refine ⟨b,bk,?_,?_,?_⟩
  · intro y hy
    have h := congrArg (Polynomial.eval y) poly
    have he : expJet s b 0 y = -(expJet a c 0 y) := by
      simpa [Q,eval_finset_sum,expJet,fun j => qv j y hy,fv y hy] using h
    linarith
  · intro y hy
    have h := congrArg (fun p : ℝ[X] => p.derivative.eval y) poly
    have he : expJet s b 1 y = -(expJet a c 1 y) := by
      simpa [Q,eval_finset_sum,derivative_sum,derivative_mul,expJet,fun j=>qd j y hy,fd y hy,
        mul_comm,mul_assoc,mul_left_comm] using h
    linarith
  · have last := congrFun eqn (Fin.last (2*r))
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,movingMatrix,Fin.val_last,
      if_true,baseJet,div_mul_eq_mul_div,←Finset.sum_div,rhs] at last
    have ff : ((2*r).factorial:ℝ) ≠ 0 := by positivity
    simpa [expJet] using (div_eq_iff ff).mp last

end ClusterMoving