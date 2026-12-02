import ClusterCardinal

/-! Local-domain Hermite calculus. Adapted from kinetic-rate-resolution MIT sources
to require derivative data only on the interval occupied by contacts and query.
The last theorem quantifies the actual modulus of the top derivative. -/
open Set Finset Polynomial
open scoped BigOperators
noncomputable section
namespace ClusterLocalHermite

theorem rolle_nodes {n : ℕ} (f f' : ℝ → ℝ) {l u : ℝ}
    (h : ∀ x ∈ Icc l u, HasDerivAt f (f' x) x) (t : Fin (n+1) → ℝ)
    (ht : StrictMono t) (htI : ∀ i, t i ∈ Icc l u) (hz : ∀ i, f (t i) = 0) :
    ∃ s : Fin n → ℝ, StrictMono s ∧ (∀ i, f' (s i)=0) ∧
      ∀ i, t i.castSucc < s i ∧ s i < t i.succ := by
  have sub (i : Fin n) : Icc (t i.castSucc) (t i.succ) ⊆ Icc l u :=
    Icc_subset_Icc (htI _).1 (htI _).2
  have ex (i : Fin n) := exists_hasDerivAt_eq_zero (ht i.castSucc_lt_succ)
    (fun x hx => (h x (sub i hx)).continuousAt.continuousWithinAt)
    ((hz i.castSucc).trans (hz i.succ).symm)
    (fun x hx => h x (sub i ⟨hx.1.le,hx.2.le⟩))
  choose y hi hs using ex
  refine ⟨y,fun i j ij => ?_,hs,hi⟩
  exact lt_of_lt_of_le (hi i).2 ((ht.monotone (show i.succ≤j.castSucc from ij)).trans (hi j).1.le)

theorem local_rolle_step {k : ℕ} (f g : ℝ → ℝ) {l u : ℝ} (der : ∀ x ∈ Icc l u, HasDerivAt f (g x) x)
    (v d : Finset ℝ) (vc : v.card = k+1) (hd : d ⊆ v)
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hz : ∀ y ∈ v, f y = 0) (hdz : ∀ y ∈ d, g y = 0) :
    ∃ w : Finset ℝ, w.card = k+d.card ∧
      (∀ y ∈ w, y ∈ Icc l u) ∧ ∀ y ∈ w, g y = 0 := by
  classical
  let t := v.orderEmbOfFin vc
  have ht := t.strictMono
  have htmem (i) : t i ∈ v := v.orderEmbOfFin_mem vc i
  obtain ⟨s,hs,hds,hbetween⟩ := rolle_nodes f g der t ht (fun i => hv _ (htmem i)) (fun i => hz _ (htmem i))
  let A := Finset.univ.image s
  have hdis : Disjoint A d := by
    apply Finset.disjoint_left.mpr
    intro y hA hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    have hV := hd hD
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (show s i ∈ Finset.univ.image t from by
      rwa [show Finset.univ.image t = v from Finset.image_orderEmbOfFin_univ v vc])
    by_cases h : j ≤ i.castSucc
    · exact (lt_of_le_of_lt (ht.monotone h) (hbetween i).1).ne hj
    · exact (lt_of_lt_of_le (hbetween i).2 (ht.monotone (show i.succ ≤ j from lt_of_not_ge h))).ne hj.symm
  refine ⟨A ∪ d, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hs.injective]
    simp
  · intro y hy
    rcases Finset.mem_union.mp hy with ha | hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(hv _ (htmem i.castSucc)).1.trans (hbetween i).1.le,
        (hbetween i).2.le.trans (hv _ (htmem i.succ)).2⟩
    · exact hv _ (hd hb)
  · intro y hy
    rcases Finset.mem_union.mp hy with ha | hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hds i
    · exact hdz _ hb

theorem local_iterated_rolle (n : ℕ) (f : ℕ → ℝ → ℝ)
    {l u : ℝ} (der : ∀ j < n, ∀ x ∈ Icc l u, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = n+1) (hv : ∀ y ∈ v, y ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) :
    ∃ y ∈ Icc l u, f n y = 0 := by
  induction n generalizing f v with
  | zero =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < v.card by omega)
    exact ⟨y,hv _ hy,hz _ hy⟩
  | succ n ih =>
    obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (f 0) (f 1) (der 0 (by omega)) v ∅ vc
      (Finset.empty_subset _) hv hz (by simp)
    exact ih (fun j => f (j+1)) (fun j hj => der (j+1) (by omega)) w (by simpa using hc) hw hg

theorem local_double_rolle {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    {l u : ℝ} (der : ∀ j < 2*r, ∀ x ∈ Icc l u, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z : ℝ} (hzm : z ∉ v)
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hzi : z ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) (hd : ∀ y ∈ v, f 1 y = 0) (hzz : f 0 z = 0) :
    ∃ y ∈ Icc l u, f (2*r) y = 0 := by
  classical
  obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (k:=r) (f 0) (f 1) (der 0 (by omega)) (insert z v) v
    (by simp [hzm,vc]) (Finset.subset_insert _ _)
    (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | h; exact hzi; exact hv _ h)
    (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | h; exact hzz; exact hz _ h) hd
  obtain ⟨y,hy,hy'⟩ := local_iterated_rolle (2*r-1) (fun j => f (j+1))
    (fun j hj => der (j+1) (by omega)) w (by omega) hw hg
  change f ((2*r-1)+1) y = 0 at hy'
  have he : (2*r-1)+1 = 2*r := by omega
  rw [he] at hy'
  exact ⟨y,hy,hy'⟩

theorem hermite_remainder {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    {l u : ℝ} (der : ∀ j < 2*r, ∀ x ∈ Icc l u, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z : ℝ} (hzm : z ∉ v)
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hzi : z ∈ Icc l u)
    (q : Polynomial ℝ) (hq : q.natDegree < 2*r)
    (hval : ∀ y ∈ v, f 0 y = q.eval y) (hder : ∀ y ∈ v, f 1 y = q.derivative.eval y) :
    ∃ y ∈ Icc l u, f 0 z - q.eval z =
      ((Lagrange.nodal v id).eval z)^2 * f (2*r) y / (2*r).factorial := by
  classical
  let N := Lagrange.nodal v id
  let W := N^2
  have hm : N.Monic := Lagrange.nodal_monic
  have hW : W.Monic := hm.pow 2
  have dg : W.natDegree = 2*r := by
    change (N^2).natDegree = _
    rw [hm.natDegree_pow]
    simp [N,Lagrange.natDegree_nodal,vc]
  have Nzero (y : ℝ) (hy : y ∈ v) : N.eval y = 0 :=
    Lagrange.eval_nodal_at_node (v:=id) hy
  have hNZ : N.eval z ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i hi he => hzm (he ▸ hi))
  have hWZ : W.eval z ≠ 0 := by simpa [W] using pow_ne_zero 2 hNZ
  let A := (f 0 z - q.eval z) / W.eval z
  let F (j : ℕ) (x : ℝ) := f j x - (Polynomial.derivative^[j] q).eval x -
    A * (Polynomial.derivative^[j] W).eval x
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) (hx : x ∈ Icc l u) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using
      ((der j hj x hx).sub (ClusterCardinal.poly_hasDerivAt (Polynomial.derivative^[j] q) x)).sub
        ((ClusterCardinal.poly_hasDerivAt (Polynomial.derivative^[j] W) x).const_mul A)
  have WF (x : ℝ) (hx : x ∈ v) : F 0 x = 0 := by
    simp [F,W,Nzero _ hx,hval _ hx]
  have WF' (x : ℝ) (hx : x ∈ v) : F 1 x = 0 := by
    simp [F,W,pow_two,Polynomial.derivative_mul,Nzero _ hx,hder _ hx]
  have wz : F 0 z = 0 := by simp [F,A,div_mul_cancel₀ _ hWZ]
  obtain ⟨y,hy,fy⟩ := local_double_rolle hr F DF v vc hzm hv hzi WF WF' wz
  have htop : f (2*r) y = A * ((2*r).factorial : ℝ) := by
    simpa [F,Polynomial.iterate_derivative_eq_zero hq,ClusterCardinal.top_derivative_monic hW dg, sub_eq_zero] using fy
  have hn : ((2*r).factorial : ℝ) ≠ 0 := by positivity
  refine ⟨y,hy,?_⟩
  change f 0 z - q.eval z = N.eval z ^ 2 * f (2*r) y / _
  rw [htop]
  unfold A
  rw [show W.eval z = N.eval z ^ 2 by simp [W]]
  field_simp

theorem lower_derivative_zero {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    {l u : ℝ} (der : ∀ j < 2*r, ∀ x ∈ Icc l u, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) (hv : ∀ y ∈ v, y ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) (hd : ∀ y ∈ v, f 1 y = 0) (m : ℕ) (hm : m < 2*r) :
    ∃ y ∈ Icc l u, f m y = 0 := by
  cases m with
  | zero =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < v.card by omega)
    exact ⟨y,hv _ hy,hz _ hy⟩
  | succ m =>
    obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (k:=r-1) (f 0) (f 1) (der 0 (by omega)) v v
      (by omega) (Finset.Subset.refl _) hv hz hd
    obtain ⟨s,hs,sc⟩ := Finset.exists_subset_card_eq (show m+1 ≤ w.card by omega)
    apply local_iterated_rolle m (fun j => f (j+1))
      (fun j hj => der (j+1) (by omega)) s sc (fun y h => hw y (hs h)) (fun y h => hg y (hs h))

theorem chain_bound (M : ℕ) (F : ℕ → ℝ → ℝ) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (der : ∀ j < M, ∀ y ∈ Icc (-H) H, HasDerivAt (F j) (F (j+1) y) y)
    (hz : ∀ j < M, ∃ y ∈ Icc (-H) H, F j y = 0)
    (top : ∀ x ∈ Icc (-H) H, |F M x| ≤ B)
    (m : ℕ) (hm : m ≤ M) (x : ℝ) (hx : x ∈ Icc (-H) H) :
    |F m x| ≤ (2*H)^(M-m)*B := by
  suffices aux : ∀ d j : ℕ, j+d = M → ∀ z ∈ Icc (-H) H, |F j z| ≤ (2*H)^d*B by
    exact aux (M-m) m (by omega) x hx
  intro d
  induction d with
  | zero =>
    intro j hj z hz'
    simpa [show j = M by omega] using top z hz'
  | succ d ih =>
    intro j hj z hz'
    obtain ⟨y,hy,hy0⟩ := hz j (by omega)
    have bound : ∀ s ∈ Icc (-H) H, ‖F (j+1) s‖ ≤ (2*H)^d*B := fun s hs =>
      by simpa only [Real.norm_eq_abs] using ih (j+1) (by omega) s hs
    have lip := (convex_Icc (-H) H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (der j (by omega) s hs).hasDerivWithinAt) bound hy hz'
    rw [hy0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at lip
    have dist : |z-y| ≤ 2*H := abs_le.mpr ⟨by linarith [hz'.1,hy.2], by linarith [hz'.2,hy.1]⟩
    calc
      _ ≤ (2*H)^d*B * |z-y| := lip
      _ ≤ (2*H)^d*B*(2*H) := mul_le_mul_of_nonneg_left dist (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem hermite_coeff_bound {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    {H B : ℝ} (der : ∀ j < 2*r, ∀ x ∈ Icc (-H) H, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hv : ∀ y ∈ v, |y| ≤ H) (top : ∀ y ∈ Icc (-H) H, |f (2*r) y| ≤ B)
    (q : Polynomial ℝ) (hq : q.natDegree < 2*r)
    (hval : ∀ y ∈ v, f 0 y = q.eval y) (hder : ∀ y ∈ v, f 1 y = q.derivative.eval y)
    (m : ℕ) (hm : m < 2*r) :
    |q.coeff m - f m 0 / m.factorial| ≤ (2*H)^(2*r-m)*B / m.factorial := by
  let F (j : ℕ) (x : ℝ) := f j x - (Polynomial.derivative^[j] q).eval x
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) (hx : x ∈ Icc (-H) H) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using (der j hj x hx).sub (ClusterCardinal.poly_hasDerivAt (Polynomial.derivative^[j] q) x)
  have zz := lower_derivative_zero hr F DF v vc (fun x hx => abs_le.mp (hv x hx))
    (by intro x hx; simp [F,hval x hx]) (by intro x hx; simp [F,hder x hx])
  have bound := chain_bound (2*r) F hH hB DF zz
    (by simpa [F,Polynomial.iterate_derivative_eq_zero hq] using top)
    m hm.le 0 ⟨neg_nonpos.mpr hH,hH⟩
  simp only [F,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,Nat.zero_add,
    Nat.descFactorial_self,nsmul_eq_mul] at bound
  have hf : 0 < (m.factorial : ℝ) := by positivity
  have rem : q.coeff m - f m 0 / m.factorial = -(f m 0 - (m.factorial : ℝ) * q.coeff m) / m.factorial := by field_simp; ring
  rw [rem, abs_div, abs_of_pos hf, abs_neg]
  exact (div_le_div_iff_of_pos_right hf).mpr bound


/-- Degree-2r Hermite surrogate with a pointwise relative remainder
controlled by the modulus of continuity of the top derivative on the actual
interval, with unrestricted relative contact spacings. -/
theorem modulusRemainder {r : ℕ} (hr : 0<r) (f : ℕ→ℝ→ℝ) {l u c ε : ℝ}
    (der : ∀ j<2*r, ∀x∈Icc l u, HasDerivAt (f j) (f (j+1) x) x)
    (modul : ∀y∈Icc l u, |f (2*r) y / (2*r).factorial - c| ≤ ε)
    (v : Finset ℝ) (vc : v.card=r) (hv : ∀y∈v, y∈Icc l u) :
    ∃ q : ℝ[X], q.natDegree<2*r ∧ (∀y∈v, q.eval y=f 0 y) ∧
      (∀y∈v, q.derivative.eval y=f 1 y) ∧ ∀z∈Icc l u,
      |f 0 z-q.eval z-((Lagrange.nodal v id).eval z)^2*c| ≤
        ((Lagrange.nodal v id).eval z)^2*ε := by
  obtain ⟨q,dq,qv,qd⟩ := ClusterCardinal.exists_hermite_interpolant hr v vc (f 0) (f 1)
  refine ⟨q,dq,qv,qd,?_⟩
  intro z hz
  by_cases zm : z∈v
  · have qz : (Lagrange.nodal v id).eval z=0 := Lagrange.eval_nodal_at_node (v:=id) zm
    simp [qv _ zm,qz]
  · obtain ⟨ξ,hξ,eξ⟩ := hermite_remainder hr f der v vc zm hv hz q dq
      (fun y hy => (qv y hy).symm) (fun y hy => (qd y hy).symm)
    rw [eξ,show ((Lagrange.nodal v id).eval z)^2*f (2*r) ξ/(2*r).factorial -
        ((Lagrange.nodal v id).eval z)^2*c =
       ((Lagrange.nodal v id).eval z)^2*(f (2*r) ξ/(2*r).factorial-c) by ring,
        abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (modul ξ hξ) (sq_nonneg _)

end ClusterLocalHermite
