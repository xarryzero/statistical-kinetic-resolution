import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Set.Card
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace ExponentialConfluence

/- The following Rolle and jet-interpolation lemmas are adapted from T1.lean,
   Kaizhe Zhang, kinetic-rate-resolution, MIT. See LICENSE.baseline. -/
/-- Rolle nodes between adjacent observations. If two Rolle nodes coincide, both
end intervals have collapsed, recovering the longer original multiplicity block. -/
theorem repeated_rolle {n : ℕ} (z : Fin (n+1) → ℝ) (hz : Monotone z)
    (g d : ℝ → ℝ) (hd : ∀ y, HasDerivAt g (d y) y) (hv : ∀ i, g (z i) = 0)
    (hrep : ∀ i : Fin n, z i.castSucc = z i.succ → d (z i.castSucc) = 0) :
    ∃ s : Fin n → ℝ, Monotone s ∧ (∀ i, d (s i)=0) ∧
      ∀ i j, i<j → s i = s j → z i.castSucc = s i ∧ z j.succ = s i := by
  have hc := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have ex (i : Fin n) : ∃ y, z i.castSucc ≤ y ∧ y ≤ z i.succ ∧ d y=0 ∧
      (y = z i.castSucc → z i.castSucc = z i.succ) ∧
      (y = z i.succ → z i.castSucc = z i.succ) := by
    rcases (hz i.castSucc_lt_succ.le).lt_or_eq with h | h
    · obtain ⟨y,hy,hd'⟩ := exists_hasDerivAt_eq_zero h hc.continuousOn
        ((hv _).trans (hv _).symm) (fun y _ => hd y)
      exact ⟨y,hy.1.le,hy.2.le,hd',fun he => (hy.1.ne' he).elim,fun he => (hy.2.ne he).elim⟩
    · exact ⟨_,le_rfl,h.le,hrep i h,fun _ => h,fun _ => h⟩
  choose s hl hu hs hleft hright using ex
  have ord {i j : Fin n} (hij : i < j) := hz (show i.succ ≤ j.castSucc from hij)
  refine ⟨s,fun i j hij => ?_,hs,?_⟩
  · rcases hij.lt_or_eq with h | rfl
    · exact (hu i).trans ((ord h).trans (hl j))
    · rfl
  · intro i j hij he
    have hi : s i = z i.succ := (hu i).antisymm ((ord hij).trans ((hl j).trans_eq he.symm))
    have hj : s j = z j.castSucc := (he.symm.trans_le ((hu i).trans (ord hij))).antisymm (hl j)
    exact ⟨(hright i hi).trans hi.symm,(hleft j hj).symm.trans (hj.symm.trans he.symm)⟩

/-- Applying a polynomial in the derivative to a finite exponential sum. -/
noncomputable def expJet {n : ℕ} (t w : Fin n → ℝ) (z : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ i, w i * p.eval (t i) * Real.exp (t i*z)

theorem exp_confluent_unisolvence (n : ℕ) {t z : Fin n → ℝ} (ht : StrictMono t) (hz : Monotone z)
    (w : Fin n → ℝ)
    (h : ∀ i j, i ≤ j → z i=z j → ∀ p : Polynomial ℝ, p.natDegree ≤ j.val-i.val → expJet t w (z i) p = 0) :
    ∀ i, w i = 0 := by
  classical
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let a (i : Fin (n+1)) := t i-t 0
    let t' (i : Fin n) := t i.succ
    let w' (i : Fin n) := w i.succ * a i.succ
    let g (y : ℝ) := ∑ i, w i * Real.exp (a i*y)
    let d (y : ℝ) := ∑ i : Fin n, w' i * Real.exp (a i.succ*y)
    have shed (i j : Fin (n+1)) (hij : i ≤ j) (he : z i=z j) (p : Polynomial ℝ)
        (hdeg : p.natDegree+1 ≤ j.val-i.val) : expJet t' w' (z i) p = 0 := by
      let q := (Polynomial.X-Polynomial.C (t 0))*p
      have hq : q.natDegree ≤ j.val-i.val := (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_X_sub_C_le _) le_rfl).trans (by omega)
      have hh := h i j hij he q hq
      unfold expJet at hh ⊢
      rw [Fin.sum_univ_succ] at hh
      simpa [q,t',w',a,mul_assoc] using hh
    have hn (v : Fin n → ℝ) (y : ℝ) : ∑ i, v i*Real.exp (a i.succ*y) =
        (∑ i, v i*Real.exp (t' i*y))*Real.exp (-(t 0*y)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,← Real.exp_add]
      congr 2
      dsimp [a,t']; ring
    have hg (i) : g (z i) = 0 := by
      have hh := h i i le_rfl rfl (1 : Polynomial ℝ) (by simp)
      have hfactor : g (z i) = expJet t w (z i) 1 * Real.exp (-(t 0*z i)) := by
        simp only [expJet,Polynomial.eval_one,mul_one,Finset.sum_mul,g]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc,← Real.exp_add]
        congr 2
        dsimp [a]; ring
      rw [hfactor,hh,zero_mul]
    have hd (y) : HasDerivAt g (d y) y := by
      have hs (i : Fin (n+1)) : HasDerivAt (fun u => w i * Real.exp (a i*u))
          (w i*a i*Real.exp (a i*y)) y := by
        convert (((hasDerivAt_id y).const_mul (a i)).exp.const_mul (w i)) using 1
        simp [id_eq,mul_comm,mul_left_comm,mul_assoc]
      have H := HasDerivAt.sum (u := Finset.univ) (fun i _ => hs i)
      convert H using 1
      change d y = ∑ i, w i*a i*Real.exp (a i*y)
      rw [Fin.sum_univ_succ]
      simp [d,w',a]
    have hdJet (y) : d y = expJet t' w' y 1 * Real.exp (-(t 0*y)) := by
      simpa [expJet,d] using hn w' y
    have hrep (i : Fin n) (hi : z i.castSucc = z i.succ) : d (z i.castSucc) = 0 := by
      rw [hdJet,shed i.castSucc i.succ i.castSucc_lt_succ.le hi 1 (by simp),zero_mul]
    obtain ⟨s,hs,hz',hr⟩ := repeated_rolle z hz _ _ hd hg hrep
    have hnew (i j : Fin n) (hij : i≤j) (he : s i=s j) (p : Polynomial ℝ)
        (hp : p.natDegree ≤ j.val-i.val) : expJet t' w' (s i) p=0 := by
      rcases hij.lt_or_eq with lt | rfl
      · obtain ⟨h1,h2⟩ := hr _ _ lt he
        rw [← h1]
        exact shed _ _ (Fin.castSucc_lt_succ_iff.mpr lt.le).le (h1.trans h2.symm) _ (by
          change p.natDegree+1 ≤ (j.val+1)-i.val; omega)
      · have hz0 : expJet t' w' (s i) 1 = 0 :=
          (mul_eq_zero.mp ((hdJet (s i)).symm.trans (hz' i))).resolve_right (Real.exp_ne_zero _)
        have hconst := Polynomial.eq_C_of_natDegree_le_zero (p := p) (by simpa using hp)
        rw [hconst]
        simp only [expJet,Polynomial.eval_C]
        simp only [expJet,Polynomial.eval_one,mul_one] at hz0
        calc
          _ = (∑ k, w' k * Real.exp (t' k * s i))*p.coeff 0 := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = 0 := by rw [hz0,zero_mul]
    have ht' : StrictMono t' := fun _ _ he => ht (Fin.succ_lt_succ_iff.mpr he)
    have htail := ih ht' hs w' hnew
    have hw (i : Fin n) : w i.succ=0 := (mul_eq_zero.mp (htail i)).resolve_right
      (sub_ne_zero.mpr (ht (show (0 : Fin (n+1)) < i.succ from Nat.succ_pos _)).ne')
    intro i
    refine Fin.cases ?_ hw i
    have h0 := hg 0
    dsimp only [g] at h0
    rw [Fin.sum_univ_succ] at h0
    simpa [hw,Real.exp_ne_zero] using h0

noncomputable def firstEqual {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => z j = z i)).min' ⟨i,by simp⟩

theorem firstEqual_mem {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    z (firstEqual z i) = z i := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j : Fin n => z j = z i)) ⟨i,by simp⟩)).2

theorem firstEqual_le {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : firstEqual z i ≤ i := by
  classical
  exact Finset.min'_le _ _ (by simp)

theorem firstEqual_congr {n : ℕ} {z : Fin n → ℝ} {i j : Fin n} (h : z i=z j) :
    firstEqual z i = firstEqual z j := by
  classical
  simp only [firstEqual,h]

noncomputable def localOrder {n : ℕ} (z : Fin n → ℝ) (i : Fin n) := i.val - (firstEqual z i).val

theorem localOrder_index {n : ℕ} {z : Fin n → ℝ} (hz : Monotone z) {i j : Fin n}
    (he : z i = z j) {l : ℕ} (hl : l ≤ j.val-i.val) (hij : i≤j) :
    ∃ k, z k=z i ∧ localOrder z k=l := by
  let a := firstEqual z i
  have hai : a.val ≤ i.val := firstEqual_le z i
  have hkj : a.val+l ≤ j.val := by omega
  let k : Fin n := ⟨a.val+l,lt_of_le_of_lt hkj j.isLt⟩
  have hlow := hz (show a ≤ k from Nat.le_add_right _ _)
  have hupp := hz (show k≤j from hkj)
  have hak : z k = z i := (hupp.trans_eq he.symm).antisymm ((firstEqual_mem z i).symm.trans_le hlow)
  refine ⟨k,hak,?_⟩
  change a.val + l - (firstEqual z k).val = l
  rw [firstEqual_congr hak]
  exact Nat.add_sub_cancel_left _ _

noncomputable def hermiteRows {n : ℕ} (t z : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w j := ∑ i, w i * (t i)^(localOrder z j) * Real.exp (t i*z j)
  map_add' x y := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.mul_sum,mul_assoc]

theorem hermiteRows_bijective {n : ℕ} {t z : Fin n → ℝ} (ht : StrictMono t) (hz : Monotone z) :
    Function.Bijective (hermiteRows t z) := by
  have hzero (w : Fin n → ℝ) (hw : hermiteRows t z w = 0) : w = 0 := by
    ext i
    apply exp_confluent_unisolvence n ht hz w _ i
    intro j k hjk he p hp
    have row (l : ℕ) (hl : l ≤ p.natDegree) : ∑ a, w a*(t a)^l*Real.exp (t a*z j) = 0 := by
      obtain ⟨u,hu,ho⟩ := localOrder_index hz he (hl.trans hp) hjk
      have hr := congrFun hw u
      change ∑ a, w a*(t a)^(localOrder z u)*Real.exp (t a*z u) = 0 at hr
      rwa [hu,ho] at hr
    unfold expJet
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    have h := congrArg (fun x : ℝ => x * p.coeff l) (row l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
    dsimp only at h
    rw [Finset.sum_mul,zero_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi : Function.Injective (hermiteRows t z) := by
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,h,sub_self]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩



noncomputable def jetConditions (S : Finset ℝ) (r : ℝ → ℕ) : Finset (ℝ ×ₗ ℕ) := by
  classical
  exact S.biUnion (fun y => (Finset.range (r y)).image (fun j => toLex (y,j)))

theorem mem_jetConditions (S : Finset ℝ) (r : ℝ → ℕ) (q : ℝ ×ₗ ℕ) :
    q ∈ jetConditions S r ↔ (ofLex q).1 ∈ S ∧ (ofLex q).2 < r (ofLex q).1 := by
  classical
  obtain ⟨⟨z,k⟩,rfl⟩ := toLex.surjective q
  simp [jetConditions]

theorem expJet_vanish_of_monomials {n : ℕ} {t w : Fin n → ℝ} {y : ℝ} {p : Polynomial ℝ}
    (h : ∀ j ≤ p.natDegree, ∑ i, w i*(t i)^j*Real.exp (t i*y) = 0) : expJet t w y p = 0 := by
  unfold expJet
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  have hh := congrArg (fun x : ℝ => x * p.coeff l) (h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  dsimp only at hh
  rw [Finset.sum_mul,zero_mul] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bundled_jet_injective {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (E : Fin n → ℝ ×ₗ ℕ) (he : StrictMono E) (r : ℝ → ℕ)
    (hr : ∀ i, (ofLex (E i)).2 < r (ofLex (E i)).1)
    (hz : ∀ i j, j < r (ofLex (E i)).1 → ∑ k, w k*(t k)^j*Real.exp (t k*(ofLex (E i)).1)=0) :
    ∀ i, w i=0 := by
  classical
  let z (i : Fin n) := (ofLex (E i)).1
  let ord (i : Fin n) := (ofLex (E i)).2
  have hm : Monotone z := Prod.Lex.monotone_fst_ofLex.comp he.monotone
  apply exp_confluent_unisolvence n ht hm w
  intro i j hij hijEq p hp
  have hs (q : Fin n) (hq : q ∈ Finset.Icc i j) : z q=z i := by
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hq
    exact ((hm v).trans_eq hijEq.symm).antisymm (hm u)
  have hcount := Finset.card_le_card_of_injOn ord (s := Finset.Icc i j) (t := Finset.range (r (z i)))
    (fun q hq => Finset.mem_range.mpr (show ord q < r (z i) from hs q hq ▸ hr q)) (by
      intro a ha b hb hab
      apply he.injective
      apply ofLex.injective
      exact Prod.ext ((hs a ha).trans (hs b hb).symm) hab)
  rw [Fin.card_Icc,Finset.card_range] at hcount
  apply expJet_vanish_of_monomials
  intro k hk
  apply hz i k
  change k < r (z i)
  have hval : i.val ≤ j.val := hij
  omega

theorem total_jet_count {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (hw : ∃ i, w i ≠ 0) (S : Finset ℝ) (r : ℝ → ℕ)
    (hz : ∀ y ∈ S, ∀ j < r y, ∑ k, w k*(t k)^j*Real.exp (t k*y)=0) :
    (jetConditions S r).card < n := by
  classical
  by_contra! hc
  let J := jetConditions S r
  let e (i : Fin n) := J.orderEmbOfFin rfl (Fin.castLE hc i)
  have he : StrictMono e := fun _ _ h => (J.orderEmbOfFin rfl).strictMono h
  have hmem (i : Fin n) := (mem_jetConditions S r (e i)).mp (J.orderEmbOfFin_mem rfl _)
  obtain ⟨i,hi⟩ := hw
  exact hi (bundled_jet_injective ht w e he r (fun j => (hmem j).2)
    (fun j => hz _ (hmem j).1) i)

theorem prescribed_jet_interpolation {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (S : Finset ℝ) (r : ℝ → ℕ) (hc : (jetConditions S r).card ≤ n)
    (value : ℝ → ℕ → ℝ) :
    let m := (jetConditions S r).card
    ∃ w : Fin m → ℝ, ∀ y ∈ S, ∀ j < r y,
      ∑ i, w i * (t (Fin.castLE hc i)) ^ j * Real.exp (t (Fin.castLE hc i)*y) = value y j := by
  classical
  let J := jetConditions S r
  let m := J.card
  let E := J.orderIsoOfFin rfl
  let z (i : Fin m) := (ofLex (E i).val).1
  let d (i : Fin m) := (ofLex (E i).val).2
  let τ (i : Fin m) := t (Fin.castLE hc i)
  let A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => ∑ k, w k*(τ k)^(d i)*Real.exp (τ k*z i)
      map_add' := fun x y => by ext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [Finset.mul_sum,mul_assoc] }
  have hin : Function.Injective A := by
    intro a b hab
    apply sub_eq_zero.mp
    have hzero : A (a-b) = 0 := by rw [map_sub,hab,sub_self]
    ext i
    apply bundled_jet_injective (t:=τ) (fun _ _ h => ht h) (a-b) (fun j => (E j).val) E.strictMono r
      (fun j => ((mem_jetConditions S r _).mp (E j).2).2) _ i
    intro j k hk
    have hj := (mem_jetConditions S r _).mp (E j).2
    let v : J := ⟨toLex (z j,k), (mem_jetConditions S r _).mpr ⟨hj.1,hk⟩⟩
    have hh := congrFun hzero (E.symm v)
    change ∑ l, (a-b) l*(τ l)^(d (E.symm v))*Real.exp (τ l*z (E.symm v))=0 at hh
    simpa [d,z,v] using hh
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hin (fun i => value (z i) (d i))
  refine ⟨w,?_⟩
  intro y hy j hj
  let v : J := ⟨toLex (y,j), (mem_jetConditions S r _).mpr ⟨hy,hj⟩⟩
  have h := congrFun hw (E.symm v)
  change ∑ l, w l*(τ l)^(d (E.symm v))*Real.exp (τ l*z (E.symm v))=value (z (E.symm v)) (d (E.symm v)) at h
  simpa [d,z,v,τ] using h

end ExponentialConfluence
