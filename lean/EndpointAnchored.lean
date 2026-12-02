import EndpointOrientation
noncomputable section
open scoped BigOperators Topology
open Filter Set ExponentialConfluence EndpointContacts EndpointOrientation
namespace EndpointAnchored

def a (t : ℝ) (m : ℕ) := (m.factorial : ℝ)⁻¹ * t^m
def poly (t : ℝ) (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, a t j*x^j
def lift (t : ℝ) (m : ℕ) (x : ℝ) :=
  a t m + (Real.exp (t*x)-poly t (m+1) x)/x^m

theorem exp_derivative (t : ℝ) (m : ℕ) :
    iteratedDeriv m (fun x => Real.exp (t*x)) = fun x => t^m * Real.exp (t*x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    convert ((((hasDerivAt_id x).const_mul t).exp).const_mul (t^m)).deriv using 1
    simp [id_eq,pow_succ,mul_comm,mul_left_comm,mul_assoc]

theorem taylor (t : ℝ) (m : ℕ) (x : ℝ) :
    taylorWithinEval (fun y => Real.exp (t*y)) m univ 0 x = poly t (m+1) x := by
  rw [taylor_within_apply]; simp [poly,iteratedDerivWithin_univ,exp_derivative,a,mul_comm,mul_left_comm]

theorem lift_zero (t : ℝ) (m : ℕ) : lift t m 0=a t m := by
  cases m with
  | zero => simp [lift,poly,a]
  | succ m => simp [lift]

theorem continuous_lift (t : ℝ) (m : ℕ) : Continuous (lift t m) := by
  apply continuous_iff_continuousAt.mpr; intro z
  by_cases hz : z=0
  · subst z
    have hs : ContDiff ℝ m (fun x : ℝ => Real.exp (t*x)) := (contDiff_const.mul contDiff_id).exp
    have h := taylor_isLittleO (s:=univ) (x₀:=0) convex_univ (mem_univ _) hs.contDiffOn
    simp only [nhdsWithin_univ,taylor,sub_zero] at h
    have hh := (tendsto_const_nhds (x:=a t m)).add h.tendsto_div_nhds_zero
    rw [ContinuousAt,lift_zero]; simpa only [add_zero] using hh
  · unfold lift poly; fun_prop (disch := exact pow_ne_zero _ hz)

theorem exact_lift {t x : ℝ} (m : ℕ) (hx : x ≠ 0) :
    Real.exp (t*x)=poly t m x + x^m*lift t m x := by
  unfold lift; rw [show poly t (m+1) x=poly t m x+a t m*x^m by exact Finset.sum_range_succ _ _]
  field_simp; ring

def rows {n : ℕ} (t : Fin n → ℝ) (m : ℕ) {p : ℕ} (x : Fin p → ℝ) :
    Matrix (Fin m ⊕ Fin p) (Fin n) ℝ :=
  fun q j => Sum.elim (fun i : Fin m => a (t j) i) (fun i : Fin p => lift (t j) m (x i)) q

theorem combination {n : ℕ} (t w : Fin n → ℝ) (m : ℕ)
    (hj : ∀ j<m, ∑ k, w k*a (t k) j = 0)
    {x : ℝ} (hx : x ≠ 0) (hL : ∑ k, w k*lift (t k) m x=0) :
    ∑ k, w k*Real.exp (t k*x)=0 := by
  simp_rw [exact_lift (t:=t _) m hx,mul_add,Finset.sum_add_distrib]
  have hp : ∑ k, w k*poly (t k) m x=0 := by
    unfold poly; simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro j hj'
    rw [← Finset.sum_mul,hj j (Finset.mem_range.mp hj'),zero_mul]
  rw [hp,zero_add]
  simpa [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using congrArg (fun r => x^m*r) hL

end EndpointAnchored
namespace EndpointAnchored
open Finset
def square {m p : ℕ} (t : Fin (m+p) → ℝ) (x : Fin p → ℝ) :
    Matrix (Fin (m+p)) (Fin (m+p)) ℝ :=
  (rows t m x).submatrix finSumFinEquiv.symm id

theorem null_impossible {m p : ℕ} {t : Fin (m+p) → ℝ} (ht : StrictMono t) {x : Fin p → ℝ}
    (hx : Function.Injective x) (w : Fin (m+p) → ℝ)
    (h : (square t x).mulVec w=0) : ∀ i, w i=0 := by
  classical
  by_contra! hn
  have eqs (j : Fin m ⊕ Fin p) : ∑ k, rows t m x j k * w k=0 := by
    simpa only [square,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Pi.zero_apply]
      using congrFun h (finSumFinEquiv j)
  have hj (j : ℕ) (hj' : j<m) : ∑ k, w k*a (t k) j=0 := by
    simpa [rows,mul_comm] using eqs (Sum.inl ⟨j,hj'⟩)
  have hr (i : Fin p) : ∑ k, w k*lift (t k) m (x i)=0 := by
    simpa [rows,mul_comm] using eqs (Sum.inr i)
  let R : Finset ℝ := Finset.univ.image x
  let S : Finset ℝ := insert 0 R
  let v (y : ℝ) := (if y=0 then m else 0)+(if y∈R then 1 else 0)
  have count : ∑ y ∈ S, v y=m+p := by
    simp only [v,sum_add_distrib]
    have hR : S.filter (fun y => y∈R) = R := by ext y; simp [S]; tauto
    have hZ : S.filter (fun y => y=0)={0} := by ext y; simp [S]; tauto
    rw [sum_ite,sum_ite]; simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,hZ,hR,Finset.card_singleton,one_nsmul,nsmul_eq_mul,mul_one]
    simp [R,Finset.card_image_of_injective _ hx]
  have at0 {j : ℕ} (h' : ∑ k, w k*a (t k) j=0) :
      ∑ k, w k*t k^j*Real.exp (t k*0)=0 := by
    simp only [mul_zero,Real.exp_zero,mul_one]
    have fact : (j.factorial : ℝ)≠0 := by positivity
    have hh := congrArg (fun r : ℝ => (j.factorial : ℝ)*r) h'
    simpa [a,Finset.mul_sum,←mul_assoc,fact,mul_comm,mul_left_comm,mul_assoc] using hh
  have hc := total_jet_count ht w hn S v (by
    intro y hy j hj'
    by_cases hy0 : y=0
    · subst y; apply at0
      by_cases hjm : j<m
      · exact hj j hjm
      · have hR : 0∈R := by
          by_contra hzero
          simp [v,hzero] at hj'
          omega
        have hmj : j=m := by simp [v,hR] at hj'; omega
        subst j
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hR
        simpa only [hi,lift_zero] using hr i
    · have hR : y∈R := (Finset.mem_insert.mp hy).resolve_left hy0
      have hj0 : j=0 := by simp [v,hy0,hR] at hj'; omega
      subst j
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
      simpa using combination t w m hj hy0 (hr i))
  rw [count_conditions,count] at hc; omega

theorem nonsingular {m p : ℕ} {t : Fin (m+p) → ℝ} (ht : StrictMono t) {x : Fin p → ℝ}
    (hx : Function.Injective x) : (square t x).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro a b h; ext i
  have hw := null_impossible ht hx (a-b) (by rw [Matrix.mulVec_sub,h,sub_self]) i
  exact sub_eq_zero.mp hw

/-- Anchored confluent determinants keep their sign as ordered physical queries move on
the entire real line. The path can take a query through the collision centre. -/
theorem strict_orientation {m p : ℕ} {t : Fin (m+p) → ℝ} (ht : StrictMono t)
    {x y : Fin p → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 < (square t x).det*(square t y).det := by
  let f (s : ℝ) := (square t (chord x y s)).det
  have hc : Continuous f := by
    apply Continuous.matrix_det; apply continuous_pi; intro i; apply continuous_pi; intro j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i|i
    · simpa [square,rows] using (continuous_const (y:=a (t j) i) : Continuous (fun _ : ℝ => a (t j) i))
    · simp only [square,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,rows,Sum.elim_inr]
      apply (continuous_lift (t j) m).comp; unfold chord; fun_prop
  have hs (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : StrictMono (chord x y s) := by
    intro i j e
    by_cases h0 : s=0
    · simpa [h0] using hx e
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx e).le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left (hy e) (lt_of_le_of_ne hs.1 (Ne.symm h0)))
  simpa [f] using sign_on_chord f hc.continuousOn (fun s h => nonsingular ht (hs s h).injective)
end EndpointAnchored

