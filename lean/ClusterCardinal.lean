import ClusterRolle
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selected MIT-licensed proofs from Kaizhe Zhang, kinetic-rate-resolution v1.0.0, T2.lean. Namespaces adapted for this private collaboration. -/
open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace ClusterCardinal

def annihilator {r : ℕ} (x : Fin r → ℝ) (z : ℝ) := ∏ i, (z - x i)

def slope {r : ℕ} (x : Fin r → ℝ) (i : Fin r) :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)

def cardinalAt {r : ℕ} (x : Fin r → ℝ) (z : ℝ) (i : Fin r) :=
  annihilator x z / ((z - x i) * slope x i)

def massScale {r : ℕ} (x w : Fin r → ℝ) (z : ℝ) :=
  (∑ i, (cardinalAt x z i)^2 / w i)⁻¹

def gapScale {r : ℕ} (x w : Fin r → ℝ) (z : ℝ) :=
  (annihilator x z)^2 * massScale x w z

def profile (ξ : ℝ) := ξ / (1+ξ)

theorem slope_ne_zero {r : ℕ} {x : Fin r → ℝ} (hx : Function.Injective x)
    (i : Fin r) : slope x i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)

theorem annihilator_ne_zero {r : ℕ} {x : Fin r → ℝ} {z : ℝ}
    (hz : ∀ i, z ≠ x i) : annihilator x z ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i))

theorem gapScale_eq_harmonic {r : ℕ} {x w : Fin r → ℝ} {z : ℝ}
    (hz : ∀ i, z ≠ x i) :
    gapScale x w z = (∑ i, 1/(w i * (z-x i)^2 * (slope x i)^2))⁻¹ := by
  have hD := annihilator_ne_zero hz
  have heq : (∑ i, (cardinalAt x z i)^2 / w i) =
      (annihilator x z)^2 * ∑ i, 1/(w i*(z-x i)^2*(slope x i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cardinalAt, div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul, ← inv_pow]
    ring
  simp [gapScale, massScale, heq, hD, mul_comm, mul_left_comm, mul_assoc]

theorem harmonic_positive {r : ℕ} (hr : 0 < r) {x w : Fin r → ℝ} {z : ℝ}
    (hx : Function.Injective x) (hz : ∀ i, z ≠ x i) (hw : ∀ i, 0 < w i) :
    0 < gapScale x w z := by
  rw [gapScale_eq_harmonic hz]
  apply inv_pos.mpr
  have h (i : Fin r) : 0 < 1/(w i*(z-x i)^2*(slope x i)^2) :=
    one_div_pos.mpr (mul_pos (mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hz i))))
      (sq_pos_of_ne_zero (slope_ne_zero hx i)))
  exact Finset.sum_pos' (fun i _ => (h i).le) ⟨⟨0, hr⟩, Finset.mem_univ _, h _⟩

theorem coupling_square_le {r : ℕ} (hr : 0 < r) {x w : Fin r → ℝ} {z : ℝ}
    (hx : Function.Injective x) (hz : ∀ i, z ≠ x i) (hw : ∀ i, 0 < w i)
    (i : Fin r) : gapScale x w z / (w i * (slope x i)^2) ≤ (z-x i)^2 := by
  let a := fun j => 1/(w j*(z-x j)^2*(slope x j)^2)
  have ha (j : Fin r) : 0 < a j :=
    one_div_pos.mpr (mul_pos (mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hz j))))
      (sq_pos_of_ne_zero (slope_ne_zero hx j)))
  have hsum : 0 < ∑ j, a j := Finset.sum_pos' (fun j _ => (ha j).le)
    ⟨⟨0, hr⟩, Finset.mem_univ _, ha _⟩
  have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)
  have hinv := one_div_le_one_div_of_le (ha i) hi
  have hden := mul_pos (hw i) (sq_pos_of_ne_zero (slope_ne_zero hx i))
  rw [div_le_iff₀ hden, gapScale_eq_harmonic hz]
  change (∑ j, a j)⁻¹ ≤ _
  calc
    _ ≤ 1 / a i := by simpa only [one_div] using hinv
    _ = _ := by simp only [a, one_div, inv_inv]; ring

theorem local_rolle_step {k : ℕ} (f g : ℝ → ℝ) (der : ∀ x, HasDerivAt f (g x) x)
    (v d : Finset ℝ) (vc : v.card = k+1) (hd : d ⊆ v) {l u : ℝ}
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hz : ∀ y ∈ v, f y = 0) (hdz : ∀ y ∈ d, g y = 0) :
    ∃ w : Finset ℝ, w.card = k+d.card ∧
      (∀ y ∈ w, y ∈ Icc l u) ∧ ∀ y ∈ w, g y = 0 := by
  classical
  let t := v.orderEmbOfFin vc
  have ht := t.strictMono
  have htmem (i) : t i ∈ v := v.orderEmbOfFin_mem vc i
  obtain ⟨s,hs,hds,hbetween⟩ := ClusterRolle.rolle_nodes f g der t ht (fun i => hz _ (htmem i))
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
    (der : ∀ j < n, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = n+1) {l u : ℝ} (hv : ∀ y ∈ v, y ∈ Icc l u)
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
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z l u : ℝ} (hzm : z ∉ v)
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

theorem poly_hasDerivAt (p : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (fun u => p.eval u) (p.derivative.eval y) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.derivative_monomial, mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow n y).const_mul a

theorem top_derivative_monic {n : ℕ} {p : Polynomial ℝ} (hm : p.Monic) (hn : p.natDegree = n) :
    Polynomial.derivative^[n] p = Polynomial.C (n.factorial : ℝ) := by
  have h := Polynomial.natDegree_iterate_derivative p n
  rw [hn, Nat.sub_self] at h
  calc
    _ = Polynomial.C ((Polynomial.derivative^[n] p).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero h
    _ = _ := by rw [Polynomial.coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self,
      ← hn, Polynomial.coeff_natDegree, show p.leadingCoeff = 1 from hm]; simp

theorem hermite_remainder {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z l u : ℝ} (hzm : z ∉ v)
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
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using
      ((der j hj x).sub (poly_hasDerivAt (Polynomial.derivative^[j] q) x)).sub
        ((poly_hasDerivAt (Polynomial.derivative^[j] W) x).const_mul A)
  have WF (x : ℝ) (hx : x ∈ v) : F 0 x = 0 := by
    simp [F,W,Nzero _ hx,hval _ hx]
  have WF' (x : ℝ) (hx : x ∈ v) : F 1 x = 0 := by
    simp [F,W,pow_two,Polynomial.derivative_mul,Nzero _ hx,hder _ hx]
  have wz : F 0 z = 0 := by simp [F,A,div_mul_cancel₀ _ hWZ]
  obtain ⟨y,hy,fy⟩ := local_double_rolle hr F DF v vc hzm hv hzi WF WF' wz
  have htop : f (2*r) y = A * ((2*r).factorial : ℝ) := by
    simpa [F,Polynomial.iterate_derivative_eq_zero hq,top_derivative_monic hW dg, sub_eq_zero] using fy
  have hn : ((2*r).factorial : ℝ) ≠ 0 := by positivity
  refine ⟨y,hy,?_⟩
  change f 0 z - q.eval z = N.eval z ^ 2 * f (2*r) y / _
  rw [htop]
  unfold A
  rw [show W.eval z = N.eval z ^ 2 by simp [W]]
  field_simp

def hermiteTerm (v : Finset ℝ) (a b : ℝ → ℝ) (i : ℝ) : Polynomial ℝ :=
  let L := Lagrange.basis v id i
  (Polynomial.C (a i) + Polynomial.C (b i - 2 * a i * L.derivative.eval i) *
    (Polynomial.X - Polynomial.C i)) * L^2

theorem hermiteTerm_value {v : Finset ℝ} (a b : ℝ → ℝ) {i y : ℝ} (hi : i ∈ v) (hy : y ∈ v) :
    (hermiteTerm v a b i).eval y = if i = y then a y else 0 := by
  classical
  by_cases he : i = y
  · subst i
    have hl : (Lagrange.basis v id y).eval y = 1 := Lagrange.eval_basis_self Function.injective_id.injOn hi
    simp [hermiteTerm, hl]
  · have hl : (Lagrange.basis v id i).eval y = 0 := Lagrange.eval_basis_of_ne (v:=id) he hy
    simp [hermiteTerm, hl, he]

theorem hermiteTerm_slope {v : Finset ℝ} (a b : ℝ → ℝ) {i y : ℝ} (hi : i ∈ v) (hy : y ∈ v) :
    (hermiteTerm v a b i).derivative.eval y = if i = y then b y else 0 := by
  classical
  by_cases he : i = y
  · subst i
    have hl : (Lagrange.basis v id y).eval y = 1 := Lagrange.eval_basis_self Function.injective_id.injOn hi
    simp [hermiteTerm, pow_two, Polynomial.derivative_mul, hl]
    ring
  · have hl : (Lagrange.basis v id i).eval y = 0 := Lagrange.eval_basis_of_ne (v:=id) he hy
    simp [hermiteTerm, pow_two, Polynomial.derivative_mul, hl, he]

theorem exists_hermite_interpolant {r : ℕ} (hr : 0 < r) (v : Finset ℝ)
    (vc : v.card = r) (a b : ℝ → ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree < 2*r ∧ (∀ y ∈ v, q.eval y = a y) ∧
      ∀ y ∈ v, q.derivative.eval y = b y := by
  classical
  let q := ∑ i ∈ v, hermiteTerm v a b i
  have degree (i : ℝ) (hi : i ∈ v) : (hermiteTerm v a b i).natDegree ≤ 2*r-1 := by
    let L := Lagrange.basis v id i
    have hL : L.natDegree = r-1 := (Lagrange.natDegree_basis Function.injective_id.injOn hi).trans (by rw [vc])
    have hA (A B : ℝ) : (Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C i)).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
      simp
    apply (Polynomial.natDegree_mul_le ..).trans
    exact (Nat.add_le_add (hA _ _) (Polynomial.natDegree_pow_le_of_le 2 hL.le)).trans (by omega)
  refine ⟨q, (Polynomial.natDegree_sum_le_of_forall_le _ _ degree).trans_lt (by omega), ?_, ?_⟩
  · intro y hy
    simp [q, Polynomial.eval_finset_sum, Finset.sum_congr rfl (fun i hi => hermiteTerm_value a b hi hy),hy]
  · intro y hy
    simp only [q, Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    rw [Finset.sum_congr rfl (fun i hi => hermiteTerm_slope a b hi hy)]
    simp [hy]

theorem exponential_hermite_uniform {r : ℕ} (hr : 0 < r) (v : Finset ℝ)
    (vc : v.card = r) (a t H : ℝ) (htH : |t| * H ≤ 1) (hv : ∀ y ∈ v, |y| ≤ H) :
    ∃ q : Polynomial ℝ, q.natDegree < 2*r ∧
      (∀ y ∈ v, q.eval y = a * Real.exp (-t*y)) ∧
      (∀ y ∈ v, q.derivative.eval y = (-t) * (a * Real.exp (-t*y))) ∧
      ∀ z, |z| ≤ H →
       let P := (Lagrange.nodal v id).eval z
       let c := (-t)^(2*r) * a / (2*r).factorial
       |a * Real.exp (-t*z) - q.eval z - P^2*c| ≤ P^2 * |c| * (2 * |t| * H) := by
  classical
  let f (j : ℕ) (x : ℝ) := (-t)^j * (a * Real.exp (-t*x))
  obtain ⟨q,hq,qa,qb⟩ := exists_hermite_interpolant hr v vc (f 0) (f 1)
  refine ⟨q,hq,by simpa [f] using qa,by simpa [f] using qb,?_⟩
  intro z hz P c
  by_cases hvz : z ∈ v
  · have hp : P = 0 := Lagrange.eval_nodal_at_node (v:=id) hvz
    simp [hp,qa z hvz,f]
  · have dj (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
      convert (((((hasDerivAt_id x).const_mul (-t)).exp).const_mul a).const_mul ((-t)^j)) using 1
      simp [f,pow_succ, mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨y,hy,he⟩ := hermite_remainder hr f dj v vc hvz (fun x hx => abs_le.mp (hv x hx))
      (abs_le.mp hz) q hq (fun x hx => (qa x hx).symm) (fun x hx => (qb x hx).symm)
    have ha : |-t*y| ≤ |t| * H := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)
    have herr := (Real.abs_exp_sub_one_le (ha.trans htH)).trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
    have he' : a * Real.exp (-t*z) - q.eval z = P^2*c*Real.exp (-t*y) := by
      simpa [f,P,c,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using he
    rw [he',show P^2*c*Real.exp (-t*y)-P^2*c = P^2*c*(Real.exp (-t*y)-1) by ring,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg P),mul_assoc 2]
    exact mul_le_mul_of_nonneg_left herr (mul_nonneg (sq_nonneg _) (abs_nonneg _))

theorem lower_derivative_zero {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {l u : ℝ} (hv : ∀ y ∈ v, y ∈ Icc l u)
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
    (der : ∀ j < M, ∀ y, HasDerivAt (F j) (F (j+1) y) y)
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
      (fun s _ => (der j (by omega) s).hasDerivWithinAt) bound hy hz'
    rw [hy0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at lip
    have dist : |z-y| ≤ 2*H := abs_le.mpr ⟨by linarith [hz'.1,hy.2], by linarith [hz'.2,hy.1]⟩
    calc
      _ ≤ (2*H)^d*B * |z-y| := lip
      _ ≤ (2*H)^d*B*(2*H) := mul_le_mul_of_nonneg_left dist (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem hermite_coeff_bound {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hv : ∀ y ∈ v, |y| ≤ H) (top : ∀ y ∈ Icc (-H) H, |f (2*r) y| ≤ B)
    (q : Polynomial ℝ) (hq : q.natDegree < 2*r)
    (hval : ∀ y ∈ v, f 0 y = q.eval y) (hder : ∀ y ∈ v, f 1 y = q.derivative.eval y)
    (m : ℕ) (hm : m < 2*r) :
    |q.coeff m - f m 0 / m.factorial| ≤ (2*H)^(2*r-m)*B / m.factorial := by
  let F (j : ℕ) (x : ℝ) := f j x - (Polynomial.derivative^[j] q).eval x
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using (der j hj x).sub (poly_hasDerivAt (Polynomial.derivative^[j] q) x)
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

theorem solve_nearby {m : ℕ} (A₀ A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {L e : ℝ}
    (hL : 0 ≤ L) (hs : L*e ≤ 1/2)
    (base : ∀ x, ‖x‖ ≤ L*‖A₀ x‖)
    (pert : ∀ x, ‖A₀ x - A x‖ ≤ e*‖x‖)
    (x₀ : Fin m → ℝ) :
    ∃ x, A x = A₀ x₀ ∧ ‖x-x₀‖ ≤ 2*L*e*‖x₀‖ ∧
      ∀ y, A y = A₀ x₀ → y = x := by
  have coerce (x : Fin m → ℝ) : ‖x‖ ≤ 2 * L * ‖A x‖ := by
    have tr : ‖A₀ x‖ ≤ ‖A₀ x - A x‖ + ‖A x‖ := by simpa using norm_add_le (A₀ x - A x) (A x)
    have q := (base x).trans (mul_le_mul_of_nonneg_left (tr.trans (add_le_add_right (pert x) _)) hL)
    nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
  have inj : Function.Injective A := by
    intro x y hxy
    have h := coerce (x-y)
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj (A₀ x₀)
  refine ⟨x,hx,?_,fun y hy => inj (hy.trans hx.symm)⟩
  have h := coerce (x-x₀)
  rw [map_sub,hx] at h
  calc
    _ ≤ 2*L*‖A₀ x₀-A x₀‖ := h
    _ ≤ 2*L*(e*‖x₀‖) := mul_le_mul_of_nonneg_left (pert x₀) (by positivity)
    _ = _ := by ring

theorem matrix_perturb {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ i j, |A i j - B i j| ≤ e) (x : Fin m → ℝ) :
    ‖A.mulVec x - B.mulVec x‖ ≤ (m:ℝ)*e*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin m, e*‖x‖ := Finset.sum_le_sum (fun j _ => by
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (herr i j) (by simpa using norm_le_pi_norm x j) (abs_nonneg _) he)
    _ = _ := by simp; ring

theorem nodal_square_coeff {r : ℕ} (hr : 0 < r) {H : ℝ} (hH : 0 ≤ H) (v : Finset ℝ)
    (vc : v.card = r) (hv : ∀ y ∈ v, |y| ≤ H) (m : ℕ) (hm : m < 2*r) :
    |((Lagrange.nodal v id)^2).coeff m| ≤ (2*H)^(2*r-m)*(2*r).factorial / m.factorial := by
  let X : Polynomial ℝ := Polynomial.X^(2*r)
  let N := Lagrange.nodal v id
  let W := N^2
  let q := X-W
  have hN : N.Monic := Lagrange.nodal_monic
  have hW : W.Monic := hN.pow 2
  have hX : X.Monic := Polynomial.monic_X_pow _
  have dX : X.natDegree = 2*r := by simp [X]
  have dW : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,N,Lagrange.natDegree_nodal,vc]
  have dq : q.natDegree < 2*r := by
    by_cases eq : q = 0
    · simp [eq]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt eq).mpr
      have d := Polynomial.degree_sub_lt (p:=X) (q:=W)
        (by rw [Polynomial.degree_eq_natDegree hX.ne_zero,Polynomial.degree_eq_natDegree hW.ne_zero,dX,dW])
        hX.ne_zero (show X.leadingCoeff = W.leadingCoeff from hX.trans hW.symm)
      simpa [q,Polynomial.degree_eq_natDegree hX.ne_zero,dX] using d
  let f (m : ℕ) (x : ℝ) := (Polynomial.derivative^[m] X).eval x
  have der (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
    simpa [f,Function.iterate_succ_apply'] using poly_hasDerivAt (Polynomial.derivative^[j] X) x
  have zero (x : ℝ) (hx : x ∈ v) : N.eval x = 0 := Lagrange.eval_nodal_at_node (v:=id) hx
  have top : ∀ x ∈ Icc (-H) H, |f (2*r) x| ≤ ((2*r).factorial:ℝ) := by
    simp [f,top_derivative_monic hX dX]
  have co := hermite_coeff_bound hr f der v vc hH (by positivity) hv top q dq
    (by intro x hx; simp [q,W,f,zero x hx])
    (by intro x hx; simp [q,W,f,pow_two,Polynomial.derivative_mul,zero x hx]) m hm
  have fm : f m 0 = 0 := by
    simp [f,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,X,Polynomial.coeff_X_pow,hm.ne]
  simpa [q,X,W,N,Polynomial.coeff_X_pow,hm.ne,fm] using co

end ClusterCardinal
