import EndpointAnchored
noncomputable section
open scoped BigOperators Topology
open Set Filter ExponentialConfluence EndpointContacts EndpointOrientation EndpointAnchored
namespace EndpointCompact

def cut (u : ℝ) := max 0 (min 1 (2*u-1))
theorem cut_nonneg (u : ℝ) : 0≤cut u := le_max_left _ _
theorem cut_le (u : ℝ) : cut u≤1 := max_le (by norm_num) (min_le_left _ _)
theorem cut_vanish {u : ℝ} (hu : u≤1/2) : cut u=0 := by
  unfold cut; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
theorem cut_one : cut 1=1 := by norm_num [cut]
theorem continuous_cut : Continuous cut := by unfold cut; fun_prop

/-- Survival coordinate u=exp(x) puts the infinite rate at u=0 and the centre at u=1.
The transition changes each anchored evaluation by a positive scale and lower jets. -/
def entry (t : ℝ) (m : ℕ) (u : ℝ) :=
  cut u*lift t m (Real.log u)+(1-cut u)*u^t

theorem continuous_entry {t : ℝ} (ht : 0≤t) (m : ℕ) : Continuous (entry t m) := by
  apply continuous_iff_continuousAt.mpr; intro u; by_cases h : u=0
  · subst u
    apply (continuousAt_congr (g:=fun x : ℝ => x^t) ?_).2 ((Real.continuous_rpow_const ht).continuousAt)
    filter_upwards [Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)] with z hz
    simp [entry, cut_vanish (le_of_lt hz)]
  · unfold entry
    apply ContinuousAt.add
    · exact continuous_cut.continuousAt.mul ((continuous_lift t m).continuousAt.comp (Real.continuousAt_log h))
    · exact (continuous_const.sub continuous_cut).continuousAt.mul (Real.continuous_rpow_const ht).continuousAt

theorem at_inf (t : ℝ) (m : ℕ) : entry t m 0=if t=0 then 1 else 0 := by
  by_cases ht : t=0 <;> simp [entry,cut_vanish (show (0:ℝ)≤1/2 by norm_num),ht,Real.zero_rpow]
theorem at_centre (t : ℝ) (m : ℕ) : entry t m 1=a t m := by simp [entry,cut_one,lift_zero]

theorem combo_exact {n : ℕ} (t w : Fin n → ℝ) (m : ℕ) (hj : ∀ j<m, ∑ k, w k*a (t k) j=0)
    {x : ℝ} (hx : x≠0) :
    ∑ k, w k * Real.exp (t k*x)=x^m*∑ k, w k*lift (t k) m x := by
  simp_rw [exact_lift (t:=t _) m hx,mul_add,Finset.sum_add_distrib]
  have hp : ∑ k, w k*poly (t k) m x=0 := by
    unfold poly; simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro j hj'
    rw [← Finset.sum_mul,hj j (Finset.mem_range.mp hj'),zero_mul]
  rw [hp,zero_add]; simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem finite_constraint {n m : ℕ} (hm : Even m) (t w : Fin n → ℝ)
    (hj : ∀ j<m, ∑ k, w k*a (t k) j=0) {u : ℝ} (hu : 0<u) (h1 : u≠1)
    (h : ∑ k, w k*entry (t k) m u=0) :
    ∑ k, w k*Real.exp (t k*Real.log u)=0 := by
  have hx : Real.log u≠0 := fun e => h1 (Real.log_injOn_pos hu (by norm_num : (1:ℝ)∈Ioi 0) (e.trans Real.log_one.symm))
  have he := combo_exact t w m hj hx
  have hw : ∑ k, w k*entry (t k) m u =
      cut u*(∑ k,w k*lift (t k) m (Real.log u))+(1-cut u)*(∑ k,w k*Real.exp (t k*Real.log u)) := by
    simp [entry,Real.rpow_def_of_pos hu,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  rw [he,←mul_assoc (1-cut u),←add_mul (cut u) ((1-cut u)*Real.log u^m) _] at hw

  have hp : 0<cut u+(1-cut u)*(Real.log u)^m := by
    by_cases h0 : cut u=0
    · simpa [h0] using hm.pow_pos hx
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (cut_nonneg u) (Ne.symm h0))
        (mul_nonneg (sub_nonneg.mpr (cut_le u)) (hm.pow_pos hx).le)
  rw [h,eq_comm] at hw
  rw [he,(mul_eq_zero.mp hw).resolve_left hp.ne',mul_zero]

end EndpointCompact
namespace EndpointCompact
open Finset
def rows {n : ℕ} (t : Fin n → ℝ) (m : ℕ) {p : ℕ} (u : Fin p → ℝ) :
    Matrix (Fin m ⊕ Fin p) (Fin n) ℝ :=
  fun q j => Sum.elim (fun i : Fin m => a (t j) i) (fun i : Fin p => entry (t j) m (u i)) q

theorem null_impossible {n m p : ℕ} (dim : m+p=n+1) (hm : Even m) {t : Fin (n+1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0=0) {u : Fin p → ℝ} (hi : Function.Injective u)
    (hu : ∀ i, 0≤u i) (w : Fin (n+1) → ℝ)
    (eqs : ∀ j, ∑ k,rows t m u j k*w k=0) : ∀ i, w i=0 := by
  classical
  by_contra! hn
  have hj (j : ℕ) (hj' : j<m) : ∑ k, w k*a (t k) j=0 := by
    simpa [rows,mul_comm] using eqs (Sum.inl ⟨j,hj'⟩)
  have hr (i : Fin p) : ∑ k, w k*entry (t k) m (u i)=0 := by simpa [rows,mul_comm] using eqs (Sum.inr i)
  let V : Finset ℝ := Finset.univ.image u
  let F : Finset ℝ := V.erase 0
  let R : Finset ℝ := F.image Real.log
  let S : Finset ℝ := insert 0 R
  let v (y : ℝ) := (if y=0 then m else 0)+(if y∈R then 1 else 0)
  have pos {y : ℝ} (h : y∈F) : 0<y := by
    obtain ⟨h0,hV⟩ := Finset.mem_erase.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hV
    exact lt_of_le_of_ne (hu i) (Ne.symm h0)
  have cr : R.card=F.card := Finset.card_image_of_injOn (fun _ ha _ hb hab => Real.log_injOn_pos (pos ha) (pos hb) hab)
  have cv : V.card=p := by simp [V,Finset.card_image_of_injective _ hi]
  have count : ∑ y ∈ S, v y=m+F.card := by
    simp only [v,sum_add_distrib]
    have hR : S.filter (fun y => y∈R) = R := by ext y; simp [S]; tauto
    have hZ : S.filter (fun y => y=0)={0} := by ext y; simp [S]; tauto
    rw [sum_ite,sum_ite]
    simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,hZ,hR,Finset.card_singleton,one_nsmul,nsmul_eq_mul,mul_one,cr]
    simp
  have at0 {j : ℕ} (h' : ∑ k, w k*a (t k) j=0) :
      ∑ k, w k*t k^j*Real.exp (t k*0)=0 := by
    simp only [mul_zero,Real.exp_zero,mul_one]
    have fact : (j.factorial : ℝ)≠0 := by positivity
    have hh := congrArg (fun r : ℝ => (j.factorial : ℝ)*r) h'
    simpa [a,Finset.mul_sum,←mul_assoc,fact,mul_comm,mul_left_comm,mul_assoc] using hh
  have budget := finite_and_infinite ht w hn S v (by
    intro y hy j hj'
    by_cases hy0 : y=0
    · subst y; apply at0
      by_cases hjm : j<m
      · exact hj j hjm
      · have hR : 0∈R := by
          by_cases hzR : (0:ℝ) ∈ R
          · exact hzR
          · exact False.elim (hjm (by simpa [v,hzR] using hj'))
        have hmj : j=m := by simp [v,hR] at hj'; omega
        subst j
        obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hR
        have hs1 : s=1 := Real.log_injOn_pos (pos hs) (by norm_num : (1:ℝ)∈Set.Ioi 0) (he.trans Real.log_one.symm)
        obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
        simpa only [hi',hs1,at_centre] using hr i
    · have hR : y∈R := (Finset.mem_insert.mp hy).resolve_left hy0
      have hj0 : j=0 := by simp [v,hy0,hR] at hj'; omega
      subst j
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hR
      have hs1 : s ≠ 1 := by intro h; simp [h] at hy0
      obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
      simpa only [pow_zero,mul_one] using finite_constraint hm t w hj (pos hs) hs1 (hi' ▸ hr i))
  rw [count] at budget
  by_cases hv : 0∈V
  · have cw : w 0=0 := by
      obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp hv
      have htiff (j : Fin (n+1)) : t j=0 ↔ j=0 := ⟨fun he => ht.injective (he.trans ht0.symm),by rintro rfl; exact ht0⟩
      simpa [hi',at_inf,htiff] using hr i
    have ce := Finset.card_erase_add_one hv
    change F.card+1=V.card at ce
    simp [cw] at budget; omega
  · have ce : F.card=p := by simpa [F,Finset.erase_eq_of_not_mem hv] using cv
    omega

def square {n m p : ℕ} (dim : m+p=n+1) (t : Fin (n+1) → ℝ) (u : Fin p → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (rows t m u).submatrix (finSumFinEquiv.trans (finCongr dim)).symm id

theorem nonsingular {n m p : ℕ} (dim : m+p=n+1) (hm : Even m) {t : Fin (n+1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0=0) {u : Fin p → ℝ}
    (hi : Function.Injective u) (hu : ∀ i, 0≤u i) : (square dim t u).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro a b h; ext i
  have hw := null_impossible dim hm ht ht0 hi hu (a-b) (by
    intro j
    have hh : (square dim t u).mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,h,sub_self]
    simpa only [square,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Pi.zero_apply]
      using congrFun hh ((finSumFinEquiv.trans (finCongr dim)) j)) i
  exact sub_eq_zero.mp hw

/-- Coherent strict signs on the full compactified physical domain. Both ordered tuples
may independently include the infinite endpoint, centre, or zero-rate endpoint. -/
theorem strict_orientation {n m p : ℕ} (dim : m+p=n+1) (hm : Even m) {t : Fin (n+1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0=0) {x y : Fin p → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxn : ∀ i, 0≤x i) (hyn : ∀ i, 0≤y i) :
    0 < (square dim t x).det*(square dim t y).det := by
  let f (s : ℝ) := (square dim t (chord x y s)).det
  have hc : Continuous f := by
    apply Continuous.matrix_det; apply continuous_pi; intro i; apply continuous_pi; intro j
    obtain ⟨i,rfl⟩ := (finSumFinEquiv.trans (finCongr dim)).surjective i
    rcases i with i|i
    · simp only [square,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,rows,Sum.elim_inl]; fun_prop
    · simp only [square,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,rows,Sum.elim_inr]
      apply (continuous_entry (ht0 ▸ ht.monotone (Fin.zero_le j)) m).comp; unfold chord; fun_prop
  have hs (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : StrictMono (chord x y s) := by
    intro i j e
    by_cases h0 : s=0
    · simpa [h0] using hx e
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx e).le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left (hy e) (lt_of_le_of_ne hs.1 (Ne.symm h0)))
  simpa [f] using sign_on_chord f hc.continuousOn (fun s h =>
    nonsingular dim hm ht ht0 (hs s h).injective (fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (hxn i)) (mul_nonneg h.1 (hyn i))))
end EndpointCompact

