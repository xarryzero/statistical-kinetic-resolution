import EndpointCompact
import EndpointProjection
open scoped BigOperators Topology
open Set Filter ExponentialConfluence EndpointContacts EndpointOrientation EndpointAnchored
noncomputable section
namespace EndpointSubgrid

theorem sorted {I : Type*} [Fintype I] {n : ℕ} (t : I → ℝ) (ht : Function.Injective t)
    (hc : Fintype.card I=n) : ∃ e : Fin n ≃ I, StrictMono (fun i => t (e i)) := by
  classical
  let V : Finset ℝ := Finset.univ.image t
  have card : V.card=n := by simp [V,Finset.card_image_of_injective _ ht,hc]
  let inward (i : I) : V := ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective inward := by
    constructor
    · intro i j e; exact ht (congrArg Subtype.val e)
    · rintro ⟨u,hu⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i,rfl⟩
  let f := Equiv.ofBijective inward bij
  let e := (V.orderIsoOfFin card).toEquiv.trans f.symm
  refine ⟨e,?_⟩
  have re (i : Fin n) : t (e i)=V.orderEmbOfFin card i := by
    exact congrArg Subtype.val (f.apply_symm_apply ((V.orderIsoOfFin card) i))
  simpa only [re] using (V.orderEmbOfFin card).strictMono

def col (m : ℕ) {p : ℕ} (x : Fin p → ℝ) (j : Fin m ⊕ Fin p) (t : ℝ) :=
  Sum.elim (fun i : Fin m => a t (i.val+1)) (fun i : Fin p => EndpointCompact.entry t (m+1) (x i)
     - EndpointCompact.entry 0 (m+1) (x i)) j

theorem augmented_times {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (hp : ∀ i, 0<t i) :
    StrictMono (Fin.cons 0 t) := by
  intro i j e
  refine Fin.cases ?_ (fun k => ?_) i e
  · intro h
    revert h; refine Fin.cases ?_ (fun v _ => ?_) j
    · simp
    · simpa using hp v
  · intro h
    revert h; refine Fin.cases ?_ (fun v h => ?_) j
    · simp
    · simpa using ht (Fin.succ_lt_succ_iff.mp h)

theorem sorted_null {m p : ℕ} (hm : Even (m+1)) {t : Fin (m+p) → ℝ}
    (ht : StrictMono t) (hp : ∀ i, 0<t i) {x : Fin p → ℝ} (hi : Function.Injective x)
    (hx : ∀ i, 0≤x i) (w : Fin (m+p) → ℝ)
    (eqs : ∀ j, ∑ k,col m x j (t k)*w k=0) : ∀ i, w i=0 := by
  let tt : Fin ((m+p)+1) → ℝ := Fin.cons 0 t
  let ww : Fin ((m+p)+1) → ℝ := Fin.cons (-(∑ k,w k)) w
  have h0 : tt 0=0 := rfl
  have hw := EndpointCompact.null_impossible (show (m+1)+p=(m+p)+1 by omega) hm
    (augmented_times ht hp) h0 hi hx ww (by
    rintro (i|i)
    · refine Fin.cases ?_ (fun l => ?_) i
      · simp [EndpointCompact.rows,ww,a,Fin.sum_univ_succ]
      · have hh := eqs (Sum.inl l)
        simpa [EndpointCompact.rows,ww,a,Fin.sum_univ_succ,tt,col] using hh
    · have hh := eqs (Sum.inr i)
      simp only [col,Sum.elim_inr,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
      simpa [EndpointCompact.rows,ww,tt,Fin.sum_univ_succ,sub_eq_add_neg,add_comm] using hh)
  exact fun i => hw i.succ

theorem physical_null {I : Type*} [Fintype I] {m p : ℕ} (hm : Even (m+1)) (card : Fintype.card I=m+p)
    {t : I → ℝ} (ht : Function.Injective t) (hp : ∀ i,0<t i) {x : Fin p → ℝ}
    (hi : Function.Injective x) (hx : ∀ i, 0≤x i) (w : I → ℝ)
    (eqs : ∀ j, ∑ k,col m x j (t k)*w k=0) : ∀ i, w i=0 := by
  obtain ⟨e,he⟩ := sorted t ht card
  have ww := sorted_null hm he (fun i => hp (e i)) hi hx (w ∘ e) (by
    intro j; simpa [Function.comp_def] using (e.sum_comp (fun k => col m x j (t k)*w k)).trans (eqs j))
  intro i; simpa using ww (e.symm i)

def raw {N : Type*} (m : ℕ) {p : ℕ} (t scale : N → ℝ) (x : Fin p → ℝ) :
    Matrix N (Fin m ⊕ Fin p) ℝ := fun i j => scale i*col m x j (t i)

theorem minor_ne {N : Type*} {m p : ℕ} (hm : Even (m+1)) {t scale : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<scale i) {x : Fin p → ℝ}
    (hi : Function.Injective x) (hx : ∀ i,0≤x i) (f : Fin m ⊕ Fin p → N) (hf : Function.Injective f) :
    EndpointBinet.minorRows (raw m t scale x) f ≠ 0 := by
  unfold EndpointBinet.minorRows
  rw [← Matrix.det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro a b h; ext i
  have hh := physical_null hm (I:=Fin m⊕Fin p) (by simp) (ht.comp hf) (fun k => hp (f k)) hi hx
    (fun k => scale (f k)*(a k-b k)) (by
    intro j
    have hsub := congrFun (show ((raw m t scale x).submatrix f id).transpose.mulVec (a-b)=0 by
      rw [Matrix.mulVec_sub,h,sub_self]) j
    simpa [Matrix.mulVec,dotProduct,raw,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using hsub)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hh i)).resolve_left (hw _).ne')

end EndpointSubgrid
namespace EndpointSubgrid
open EndpointProjection EndpointBinet
theorem raw_strict {N : Type*} {m p : ℕ} (hm : Even (m+1)) {t scale : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<scale i) {x y : Fin p → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxn : ∀ i,0≤x i) (hyn : ∀ i,0≤y i)
    (f : Fin m ⊕ Fin p → N) (hf : Function.Injective f) :
    0 < minorRows (raw m t scale x) f * minorRows (raw m t scale y) f := by
  let F (s : ℝ) := minorRows (raw m t scale (chord x y s)) f
  have hc : Continuous F := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i; apply continuous_pi; intro j
    cases j with
    | inl j => unfold raw col; simp [Matrix.submatrix_apply]; fun_prop
    | inr j =>
      change Continuous (fun s : ℝ => scale (f i)*
        (EndpointCompact.entry (t (f i)) (m+1) (chord x y s j)-EndpointCompact.entry 0 (m+1) (chord x y s j)))
      have hch : Continuous (fun s => chord x y s j) := by unfold chord; fun_prop
      exact continuous_const.mul (((EndpointCompact.continuous_entry (hp _).le _).comp hch).sub
        ((EndpointCompact.continuous_entry le_rfl _).comp hch))
  have hs (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : StrictMono (chord x y s) := by
    intro i j e
    by_cases h0 : s=0
    · simpa [h0] using hx e
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx e).le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left (hy e) (lt_of_le_of_ne hs.1 (Ne.symm h0)))
  simpa [F] using sign_on_chord F hc.continuousOn (fun s h =>
    minor_ne hm ht hp hw (hs s h).injective (fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (hxn i)) (mul_nonneg h.1 (hyn i))) f hf)

def lower {N : Type*} (m : ℕ) (t sc : N → ℝ) : Matrix N (Fin m) ℝ :=
  fun i j => sc i * a (t i) (j.val+1)
def remote {N : Type*} (m : ℕ) {p : ℕ} (t sc : N → ℝ) (x : Fin p → ℝ) : Matrix N (Fin p) ℝ :=
  fun i j => sc i * (EndpointCompact.entry (t i) (m+1) (x j)-EndpointCompact.entry 0 (m+1) (x j))

theorem join {N : Type*} {m p : ℕ} (t sc : N → ℝ) (x : Fin p → ℝ) :
    cols (lower m t sc) (remote m t sc x)=raw m t sc x := by
  ext i (j|j) <;> rfl

theorem lower_ne {N : Type*} {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i)
    (f : Fin m → N) (hf : Function.Injective f) : minorRows (lower m t sc) f ≠ 0 := by
  unfold minorRows
  rw [←Matrix.det_transpose,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro a b h; ext i
  let x : Fin 0 → ℝ := Fin.elim0
  have hh := physical_null hm (by simp : Fintype.card (Fin m)=m+0) (ht.comp hf) (fun k => hp (f k))
    (show Function.Injective x from fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun k => sc (f k)*(a k-b k)) (by
    rintro (l|j)
    · have hsub := congrFun (show ((lower m t sc).submatrix f id).transpose.mulVec (a-b)=0 by rw [Matrix.mulVec_sub,h,sub_self]) l
      simpa [col,lower,Matrix.mulVec,dotProduct,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using hsub
    · exact Fin.elim0 j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hh i)).resolve_left (hw _).ne')

/-- All ordered minors of the projected exponential observation kernel are strictly positive
right through the compactified endpoints, in arbitrary finite dimension. -/
theorem projected_tp {N : Type*} [Fintype N] {m p : ℕ} (hm : Even (m+1))
    {t sc : N → ℝ} (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i)
    {x y : Fin p → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hxn : ∀ i,0≤x i) (hyn : ∀ i,0≤y i)
    (dim : m+p ≤ Fintype.card N) :
    let L := lower m t sc
    0 < ((residual L (remote m t sc x)).transpose * residual L (remote m t sc y)).det := by
  classical
  dsimp only
  have he : Nonempty ((Fin m ⊕ Fin p) ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using dim)
  obtain ⟨f⟩ := he
  refine projected_positive _ _ _ ?_ ?_ ⟨f,f.injective⟩
  · apply positive_mixed_gram
    · intro g hg
      exact mul_self_pos.mpr (lower_ne hm ht hp hw g hg)
    · exact ⟨fun i => f (Sum.inl i),f.injective.comp Sum.inl_injective⟩
  · simpa only [join] using raw_strict hm ht hp hw hx hy hxn hyn
end EndpointSubgrid

