import ClusterNodal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected MIT-licensed proofs from Kaizhe Zhang, kinetic-rate-resolution v1.0.0, RealNodes.lean. Namespaces adapted for this private collaboration. -/
open Polynomial Finset
open scoped BigOperators
noncomputable section
namespace ClusterRealNodes

theorem noQuadratic {r : ℕ} {F : ℝ[X]} (hdeg : F.natDegree = r+1)
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (hort : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0)
    (a c : ℝ) (hc : 0 ≤ c) : ¬ ((X-C a)^2+C c) ∣ F := by
  intro ⟨q, hq⟩
  have hF : F ≠ 0 := by intro h; simp [h] at hdeg
  have hqn : q ≠ 0 := by intro h; simp [h] at hq; exact hF hq
  have hd : (((X-C a)^2+C c) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_C,natDegree_pow,natDegree_X_sub_C]
  have hgn : (((X-C a)^2+C c) : ℝ[X]) ≠ 0 := by intro h; simp [h] at hd
  have d := congrArg Polynomial.natDegree hq
  rw [hdeg,natDegree_mul hgn hqn,hd] at d
  have dq : q.natDegree < r := by omega
  have dl : ((X-C a)*q).natDegree ≤ r := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hqn,natDegree_X_sub_C]; omega
  have p₁ := hpos _ (mul_ne_zero (X_sub_C_ne_zero a) hqn) dl
  have p₂ := hpos q hqn dq.le
  have he := hort q dq
  have ident : F*q = ((X-C a)*q)^2+(C c)*q^2 := by rw [hq]; ring
  rw [ident,map_add,← smul_eq_C_mul,map_smul,smul_eq_mul] at he
  linarith only [he,p₁,mul_nonneg hc p₂.le]

theorem splitsSimple {r : ℕ} {F : ℝ[X]} (hdeg : F.natDegree = r+1)
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (hort : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0) :
    F.Splits (RingHom.id ℝ) ∧ F.roots.Nodup := by
  classical
  have hno := noQuadratic hdeg L hpos hort
  have hn : F ≠ 0 := by intro h; simp [h] at hdeg
  constructor
  · right
    intro g hg hd
    rw [Polynomial.map_id] at hd
    obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z g = 0 :=
      IsAlgClosed.exists_aeval_eq_zero _ g (degree_pos_of_irreducible hg).ne'
    by_cases him : z.im = 0
    · lift z to ℝ using him
      erw [Polynomial.aeval_ofReal] at hz
      rw [RCLike.ofReal_eq_zero] at hz
      exact degree_eq_one_of_irreducible_of_root hg hz
    · exfalso
      have hfac := dvd_trans (g.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him) hd
      apply hno z.re (z.im^2) (sq_nonneg _)
      have e : ((X-C z.re)^2+C (z.im^2) : ℝ[X]) =
          X^2-C (2*z.re)*X+C (‖z‖^2) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [map_add,map_mul,map_pow, map_ofNat]
        ring
      rwa [e]
  · apply Multiset.nodup_iff_count_le_one.2
    intro a
    rw [count_roots]
    by_contra! h
    have d := (le_rootMultiplicity_iff hn).1 (show 2 ≤ F.rootMultiplicity a by omega)
    apply hno a 0 (by rfl)
    simpa using d

theorem generateQuadrature {r : ℕ} (hr : 0 < r) {F : ℝ[X]} (hm : F.Monic)
    (hd : F.natDegree = r+1) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (ho : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0) :
    ∃ v : Fin (r+1) → ℝ, Function.Injective v ∧ F = Lagrange.nodal Finset.univ v ∧
      ∃! w : Fin (r+1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i) * w i := by
  classical
  obtain ⟨hs,hn⟩ := splitsSimple hd L hp ho
  let s := F.roots.toFinset
  have hc : Fintype.card s = r+1 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn, ←hd]
    simpa using (natDegree_eq_card_roots hs).symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  let v (i : Fin (r+1)) : ℝ := (e i : ℝ)
  have hi : Function.Injective v := Subtype.val_injective.comp e.injective
  have hnod : Lagrange.nodal Finset.univ v = F := by
    calc
      Lagrange.nodal Finset.univ v = ∏ i : s, (X-C (i : ℝ)) := e.prod_comp (fun i : s => X-C (i : ℝ))
      _ = ∏ i ∈ s, (X-C i) := Finset.prod_coe_sort s (fun j : ℝ => (X-C j : ℝ[X]))
      _ = (F.roots.map fun a => X-C a).prod := by
        change (s.val.map _).prod = _
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
      _ = F := (eq_prod_roots_of_monic_of_splits_id hm hs).symm
  exact ⟨v,hi,hnod.symm,ClusterNodal.positiveRecovery hr v hi L h1 hp (by rwa [hnod])⟩

theorem anchoredRecovery {r : ℕ} (hr : 0<r) {Q : ℝ[X]} (hm : Q.Monic)
    (hd : Q.natDegree = r) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0<L (p^2))
    (z scale : ℝ) (he : ∀ p : ℝ[X], p.natDegree ≤ r → L (Q*p)=scale*p.eval z) :
    ∃ (v w : Fin (r+1) → ℝ) (a : Fin (r+1)), Function.Injective v ∧
      v a = z ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w a=scale/Q.eval z ∧
      (∀ i, i≠a → Q.eval (v i)=0) ∧
      ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i)*w i := by
  classical
  let F := (X-C z)*Q
  have hmF : F.Monic := (monic_X_sub_C z).mul hm
  have hdF : F.natDegree=r+1 := by
    rw [show F = _ from rfl,natDegree_mul (X_sub_C_ne_zero z) hm.ne_zero,hd,natDegree_X_sub_C]; omega
  have horth (q : ℝ[X]) (dq : q.natDegree<r) : L (F*q)=0 := by
    have dd : ((X-C z)*q).natDegree ≤ r := by
      exact (natDegree_mul_le ..).trans (by rw [natDegree_X_sub_C]; omega)
    rw [show F*q=Q*((X-C z)*q) by dsimp [F]; ring,he _ dd]
    simp
  obtain ⟨v,hv,hF,w,⟨hw,hw1,hwq⟩,_⟩ := generateQuadrature hr hmF hdF L h1 hp horth
  have evz : F.eval z=0 := by simp [F]
  rw [hF,Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at evz
  obtain ⟨a,_,ha⟩ := evz
  have haz := (sub_eq_zero.mp ha).symm
  have other (i : Fin (r+1)) (hia : i ≠ a) : Q.eval (v i)=0 := by
    have e : F.eval (v i)=0 := by rw [hF]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hz' : v i≠z := by rw [←haz]; exact hv.ne hia
    simpa [F,sub_ne_zero.mpr hz'] using e
  have hn : Q.eval z≠0 := by
    intro h
    have hneg := he Q hd.le
    rw [h,mul_zero,←pow_two] at hneg
    exact (hp Q hm.ne_zero hd.le).ne' hneg
  have eq1 := he 1 (by simp)
  simp only [mul_one,eval_one] at eq1
  have hsum := hwq Q (by omega)
  rw [Finset.sum_eq_single a] at hsum
  · refine ⟨v,w,a,hv,haz,hw,hw1,?_,other,hwq⟩
    apply (eq_div_iff hn).2
    rw [haz] at hsum
    rw [mul_comm,←hsum,eq1]
  · intro i _ hia
    simp [other i hia]
  · simp

end ClusterRealNodes
