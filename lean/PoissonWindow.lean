import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Set
noncomputable section
namespace PoissonWindow
/-- Directed KL for positive scalar Poisson means, with exposure factored out. -/
def kl (u v : ℝ) := u * (Real.log u - Real.log v) + (v-u)

theorem sandwich {u v a b : ℝ} (ha : 0<a) (ua : a≤u) (va : a≤v)
    (ub : u≤b) (vb : v≤b) :
    (v-u)^2/b ≤ 2*kl u v ∧ 2*kl u v ≤ (v-u)^2/a := by
  let d := v-u
  let g := fun s : ℝ => u+s*d
  let F := fun s : ℝ => u*(Real.log u-Real.log (g s))+s*d
  have span (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : g s ∈ Icc a b := by
    have e : g s=(1-s)*u+s*v := by dsimp [g,d]; ring
    rw [e]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ua),
                         mul_nonneg hs.1 (sub_nonneg.mpr va)],
           by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ub),
                         mul_nonneg hs.1 (sub_nonneg.mpr vb)]⟩
  have D (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivAt F (s*d^2 / g s) s := by
    have gp := ha.trans_le (span s hs).1
    have dg : HasDerivAt g d s := by
      simpa [g] using (((hasDerivAt_id s).mul_const d).const_add u)
    have h := ((dg.log gp.ne').const_sub (Real.log u)).const_mul u
    convert h.add ((hasDerivAt_id s).mul_const d) using 1
    dsimp [g] at gp ⊢
    field_simp; ring
  let Q := fun (j s:ℝ) => s^2*d^2/(2*j)
  have Qd (j s : ℝ) : HasDerivAt (Q j) (s*d^2/j) s := by
    convert ((((hasDerivAt_id s).pow 2).mul_const (d^2)).div_const (2*j)) using 1
    dsimp [Q]; ring
  have bp := ha.trans_le (ua.trans ub)
  have G (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      s*d^2/b ≤ s*d^2/g s ∧ s*d^2/g s ≤ s*d^2/a :=
    ⟨div_le_div_of_nonneg_left (mul_nonneg hs.1 (sq_nonneg _)) (ha.trans_le (span s hs).1) (span s hs).2,
     div_le_div_of_nonneg_left (mul_nonneg hs.1 (sq_nonneg _)) ha (span s hs).1⟩
  have mono (A A' : ℝ→ℝ) (H : ∀ s∈Icc (0:ℝ) 1, HasDerivAt A (A' s) s)
      (Hn : ∀ s∈Icc (0:ℝ) 1, 0 ≤ A' s) : A 0 ≤ A 1 :=
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun s hs => (H s hs).continuousAt.continuousWithinAt)
      (fun s hs => (H s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => Hn s (interior_subset hs))) (by simp) (by simp) zero_le_one
  have lb := mono (fun s => F s - Q b s) _ (fun s hs => (D s hs).sub (Qd b s))
      (fun s hs => sub_nonneg.mpr (G s hs).1)
  have up := mono (fun s => Q a s - F s) _ (fun s hs => (Qd a s).sub (D s hs))
      (fun s hs => sub_nonneg.mpr (G s hs).2)
  simp [F,Q,g,d] at lb up
  unfold kl
  constructor <;> linarith [show (v-u)^2/b = 2*((v-u)^2/(2*b)) by ring,
                          show (v-u)^2/a = 2*((v-u)^2/(2*a)) by ring]

theorem channels {n : ℕ} (u v a b e : Fin n → ℝ)
    (ha : ∀ i,0<a i) (ua : ∀ i,a i≤u i) (va : ∀ i,a i≤v i)
    (ub : ∀ i,u i≤b i) (vb : ∀ i,v i≤b i) (he : ∀ i,0≤e i) :
    (∑ i, e i*((v i-u i)^2/b i)) ≤ ∑ i,e i*(2*kl (u i) (v i)) ∧
    (∑ i,e i*(2*kl (u i) (v i))) ≤ ∑ i,e i*((v i-u i)^2/a i) := by
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sandwich (ha i) (ua i) (va i) (ub i) (vb i)).1 (he i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sandwich (ha i) (ua i) (va i) (ub i) (vb i)).2 (he i)⟩
def fisher {n : ℕ} (e p u v : Fin n → ℝ) := ∑ i,e i*((v i-u i)^2/p i)
def cost {n : ℕ} (e u v : Fin n → ℝ) := ∑ i,e i*(2*kl (u i) (v i))

/-- Localization of the exact minimum KL for arbitrary positive mean alternatives.
d is any lower bound on Fisher squared separation, U any witnessed upper bound.
All finite-width premises are in raw measurement units. -/
theorem inf_separation {n : ℕ} (e p u : Fin n→ℝ) (C : Set (Fin n→ℝ))
    {t m e₀ d U : ℝ} (tp : 0<t) (t1 : t<1) (mp : 0<m) (ep : 0<e₀)
    (fl : ∀ i,m≤p i) (pu : ∀ i,p i≤1) (ef : ∀ i,e₀≤e i)
    (u0 : ∀ i,0<u i) (u1 : ∀ i,u i≤1) (ref : ∀ i,|u i-p i|≤t*m/2)
    (bounds : ∀ v∈C,∀ i,0<v i ∧ v i≤1) (low : ∀ v∈C,d≤fisher e p u v)
    (wit : ∃ v∈C,fisher e p u v≤U)
    (small : U/(1-t) ≤ e₀*(t*m/2)^2) :
    d/(1+t) ≤ sInf (cost e u '' C) ∧ sInf (cost e u '' C) ≤ U/(1-t) := by
  obtain ⟨v₀,hv₀,h₀⟩ := wit
  have ppos (i) := mp.trans_le (fl i)
  have epos (i) := ep.trans_le (ef i)
  have tpos : 0<1-t := by linarith
  have plus : 0<1+t := by linarith
  have basic (v) (hv : v∈C) :
      (∀ i,e₀*(v i-u i)^2 ≤ fisher e p u v) ∧ (∀ i,e₀*(v i-u i)^2 ≤ cost e u v) := by
    constructor
    · intro i
      have term (j) : 0≤ e j*((v j-u j)^2/p j) := mul_nonneg (epos j).le (div_nonneg (sq_nonneg _) (ppos j).le)
      have m₁ : (v i-u i)^2 ≤ (v i-u i)^2/p i := (le_div_iff₀ (ppos i)).2
        (by nlinarith [mul_nonneg (sq_nonneg (v i-u i)) (sub_nonneg.mpr (pu i))])
      exact (mul_le_mul (ef i) m₁ (sq_nonneg _) (epos i).le).trans
        (Finset.single_le_sum (fun j _ => term j) (Finset.mem_univ i))
    · have loc (j) := (sandwich (lt_min (u0 j) (bounds v hv j).1)
          (min_le_left ..) (min_le_right ..) (u1 j) (bounds v hv j).2).1
      simp only [div_one] at loc
      intro i
      exact (mul_le_mul (ef i) (loc i) (sq_nonneg _) (epos i).le).trans
        (Finset.single_le_sum (fun j _ => mul_nonneg (epos j).le ((sq_nonneg _).trans (loc j))) (Finset.mem_univ i))
  have compare (v) (hv : ∀ i, e₀*(v i-u i)^2 ≤ e₀*(t*m/2)^2) :
      fisher e p u v/(1+t) ≤ cost e u v ∧ cost e u v ≤ fisher e p u v/(1-t) := by
    have rad : 0≤t*m/2 := by positivity
    have band (i) : |v i-u i|≤t*m/2 := by
      have h := le_of_mul_le_mul_left (hv i) ep
      rw [←sq_abs (v i-u i)] at h
      exact (sq_le_sq₀ (abs_nonneg _) rad).mp h
    have both (i) : |u i-p i|≤t*p i ∧ |v i-p i|≤t*p i := by
      have k := mul_le_mul_of_nonneg_left (fl i) tp.le
      exact ⟨by linarith [ref i],by
        have z := abs_add_le (v i-u i) (u i-p i)
        rw [sub_add_sub_cancel] at z
        linarith [ref i,band i]⟩
    obtain ⟨hl,hr⟩ := channels u v (fun i => (1-t)*p i) (fun i => (1+t)*p i) e
      (fun i => mul_pos tpos (ppos i)) (fun i => by change (1-t)*p i ≤ u i; linarith only [(abs_le.mp (both i).1).1])
      (fun i => by change (1-t)*p i ≤ v i; linarith only [(abs_le.mp (both i).2).1]) (fun i => by change u i ≤ (1+t)*p i; linarith only [(abs_le.mp (both i).1).2])
      (fun i => by change v i ≤ (1+t)*p i; linarith only [(abs_le.mp (both i).2).2]) (fun i => (epos i).le)
    have eq (c : ℝ) : (∑ i,e i*((v i-u i)^2/(c*p i))) = fisher e p u v/c := by
      unfold fisher
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq] at hl hr
    exact ⟨hl,hr⟩
  have nnU : 0≤U := (Finset.sum_nonneg fun i _ => mul_nonneg (epos i).le
    (div_nonneg (sq_nonneg _) (ppos i).le)).trans h₀
  have Us : U ≤ U/(1-t) := (le_div_iff₀ tpos).2 (by nlinarith [mul_nonneg tp.le nnU])
  have low' (v) (hv : v∈C) : d/(1+t) ≤ cost e u v := by
    by_cases near : cost e u v ≤ U/(1-t)
    · exact (div_le_div_of_nonneg_right (low v hv) plus.le).trans
        (compare v fun i => ((basic v hv).2 i).trans (near.trans small)).1
    · have du := (low v₀ hv₀).trans h₀
      have lim : d/(1+t) ≤ U := (div_le_iff₀ plus).2 (by nlinarith [mul_nonneg tp.le nnU])
      exact (lim.trans Us).trans (le_of_not_ge near)
  have hi := (compare v₀ fun i => ((basic v₀ hv₀).1 i).trans (h₀.trans (Us.trans small))).2
  have ne : (cost e u '' C).Nonempty := ⟨_,v₀,hv₀,rfl⟩
  have lb : ∀ x∈cost e u '' C,d/(1+t) ≤ x := by rintro _ ⟨v,hv,rfl⟩;exact low' v hv
  exact ⟨le_csInf ne lb,(csInf_le ⟨_,lb⟩ (show cost e u v₀∈cost e u '' C from ⟨_,hv₀,rfl⟩)).trans
    (hi.trans (div_le_div_of_nonneg_right h₀ tpos.le))⟩
end PoissonWindow