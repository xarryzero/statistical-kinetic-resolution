import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Sqrt
open scoped InnerProductSpace
namespace BudgetDistortion
noncomputable section

/-- A plane with two Euclidean unit coordinate vectors of cosine c.
p and q are their positive metric lengths; d is their metric cross term. -/
def plane (a d b x y : ℝ) := a*x^2+2*d*x*y+b*y^2
def Sandwich (m M c p q d : ℝ) : Prop := ∀ x y : ℝ,
  m*plane 1 c 1 x y ≤ plane (p^2) d (q^2) x y ∧
  plane (p^2) d (q^2) x y ≤ M*plane 1 c 1 x y

def plusPart (m c : ℝ) := m*(1+c)
def minusPart (M c : ℝ) := M*(1-c)
def warped (m M c : ℝ) := (plusPart m c-minusPart M c)/(plusPart m c+minusPart M c)

theorem psd_discriminant {a b d : ℝ} (h : ∀ x y, 0 ≤ plane a d b x y) :
    d^2 ≤ a*b := by
  have hh := discrim_le_zero (a:=a) (b:=2*d) (c:=b)
    (fun x => (show 0 ≤ a*(x*x)+(2*d)*x+b by simpa [plane,pow_two] using h x 1))
  unfold discrim at hh
  nlinarith

theorem cross_bounds {m M c p q d : ℝ} (hm : 0<m) (hM : m≤M)
    (hp : 0<p) (hq : 0<q) (h : Sandwich m M c p q d) :
    plusPart m c - p*q ≤ d ∧ p*q - minusPart M c ≤ d := by
  have h1 := h 1 0
  have h2 := h 0 1
  simp [plane] at h1 h2
  have hL : (d-m*c)^2 ≤ (p^2-m)*(q^2-m) :=
    psd_discriminant (fun x y => by have H := (h x y).1; dsimp [plane] at *; linarith)
  have hU : (M*c-d)^2 ≤ (M-p^2)*(M-q^2) :=
    psd_discriminant (fun x y => by have H := (h x y).2; dsimp [plane] at *; linarith)
  have hmin : m ≤ p*q := by
    rcases le_total p q with h' | h'
    · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h')]
    · nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h')]
  have hmax : p*q ≤ M := by nlinarith [sq_nonneg (p-q)]
  have hlow : (d-m*c)^2 ≤ (p*q-m)^2 := by
    nlinarith [mul_nonneg hm.le (sq_nonneg (p-q))]
  have hupp : (M*c-d)^2 ≤ (M-p*q)^2 := by
    nlinarith [mul_nonneg (hm.le.trans hM) (sq_nonneg (p-q))]
  obtain ⟨HL,_⟩ := abs_le.mp ((sq_le_sq.mp hlow).trans_eq (abs_of_nonneg (sub_nonneg.mpr hmin)))
  obtain ⟨_,HU⟩ := abs_le.mp ((sq_le_sq.mp hupp).trans_eq (abs_of_nonneg (sub_nonneg.mpr hmax)))
  dsimp [plusPart,minusPart]; constructor <;> linarith

theorem warped_le {m M c p q d : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c)
    (hc1 : c≤1) (hp : 0<p) (hq : 0<q) (h : Sandwich m M c p q d) :
    warped m M c ≤ d/(p*q) := by
  have ha : 0 < plusPart m c := mul_pos hm (by linarith)
  have hb : 0 ≤ minusPart M c := mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1)
  have H := cross_bounds hm hM hp hq h
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha hb) (mul_pos hp hq)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr H.1) hb, mul_nonneg (sub_nonneg.mpr H.2) ha.le]

theorem extremal_plane {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    let a := (plusPart m c+minusPart M c)/2
    let d := (plusPart m c-minusPart M c)/2
    Sandwich m M c (Real.sqrt a) (Real.sqrt a) d ∧ d/a=warped m M c := by
  dsimp only
  have ha : 0 < plusPart m c := mul_pos hm (by linarith)
  have hb : 0 ≤ minusPart M c := mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1)
  have hs := Real.sq_sqrt (show 0≤(plusPart m c + minusPart M c)/2 by linarith)
  constructor
  · intro x y
    rw [hs]
    dsimp [plane, plusPart,minusPart]
    constructor
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hc1)) (sq_nonneg (x-y))]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hM) (show 0≤1+c by linarith)) (sq_nonneg (x+y))]
  · unfold warped
    field_simp [ne_of_gt (add_pos_of_pos_of_nonneg ha hb)]

def rayCost (s a : ℝ) := 1 + 2*s*a+s^2
def worstSq (m M c : ℝ) := 1 - (min (warped m M c) 0)^2

theorem ray_minimum (a : ℝ) :
    IsLeast {x : ℝ | ∃ s : ℝ, 0≤s ∧ x=rayCost s a} (1-(min a 0)^2) := by
  constructor
  · refine ⟨-(min a 0), neg_nonneg.mpr (min_le_right _ _), ?_⟩
    rcases le_total a 0 with h|h
    · rw [min_eq_left h]; unfold rayCost; ring
    · rw [min_eq_right h]; simp [rayCost]
  · rintro _ ⟨s,hs,rfl⟩
    rcases le_total a 0 with h|h
    · rw [min_eq_left h]; dsimp [rayCost]; nlinarith [sq_nonneg (s+a)]
    · rw [min_eq_right h]; dsimp [rayCost]; nlinarith [mul_nonneg hs h,sq_nonneg s]

theorem warped_mono {m M c z : ℝ} (hm : 0<m) (hM : m≤M)
    (hc : 0≤c) (hcz : c≤z) (hz : z≤1) : warped m M c ≤ warped m M z := by
  have hh : ∀ u : ℝ, 0≤u → u≤1 → 0<plusPart m u+minusPart M u := by
    intro u hu hu1
    exact add_pos_of_pos_of_nonneg (mul_pos hm (by linarith))
      (mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hu1))
  apply (div_le_div_iff₀ (hh c hc (hcz.trans hz)) (hh z (hc.trans hcz) hz)).2
  dsimp [plusPart,minusPart]
  nlinarith [mul_nonneg (mul_nonneg hm.le (hm.le.trans hM)) (sub_nonneg.mpr hcz)]

/-- Sharp lower estimate over *all* cone directions once their Euclidean
cosines have lower bound c. The scale s is measured in actual metric units. -/
theorem budget_floor {m M c z p q d s : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c)
    (hcz : c≤z) (hz : z≤1) (hp : 0<p) (hq : 0<q) (hs : 0≤s)
    (h : Sandwich m M z p q d) : worstSq m M c ≤ rayCost s (d/(p*q)) := by
  have ha := (warped_mono hm hM hc hcz hz).trans (warped_le hm hM (hc.trans hcz) hz hp hq h)
  have H := (ray_minimum (warped m M c)).2 (show rayCost s (warped m M c) ∈ _ from ⟨s,hs,rfl⟩)
  dsimp [worstSq,rayCost] at *
  nlinarith [mul_nonneg hs (sub_nonneg.mpr ha)]

theorem threshold {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    worstSq m M c = 1 ↔ M-m ≤ (M+m)*c := by
  have hd : 0 < plusPart m c+minusPart M c := add_pos_of_pos_of_nonneg (mul_pos hm (by linarith))
    (mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1))
  have hsign : 0 ≤ warped m M c ↔ M-m ≤ (M+m)*c := by
    rw [warped,le_div_iff₀ hd]
    dsimp [plusPart,minusPart]; constructor <;> intro h <;> linarith
  rw [←hsign]
  unfold worstSq
  constructor
  · intro he
    rcases le_total 0 (warped m M c) with h|h
    · exact h
    · rw [min_eq_left h] at he; nlinarith
  · intro h; rw [min_eq_right h]; ring

theorem eta_formula {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    let η := (M-m)/(M+m)
    warped m M c = (c-η)/(1-η*c) := by
  dsimp only
  have h0 : 0 < M+m := by linarith
  have h1 : 0<plusPart m c + minusPart M c := add_pos_of_pos_of_nonneg (mul_pos hm (by linarith))
    (mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1))
  have hd : 0 < 1-(M-m)/(M+m)*c := by
    rw [div_mul_eq_mul_div,sub_pos,div_lt_one h0]
    dsimp [plusPart,minusPart] at h1; linarith
  apply (div_eq_div_iff h1.ne' hd.ne').2
  dsimp [plusPart,minusPart]
  field_simp [h0.ne']; ring

theorem positive_floor {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    0 < worstSq m M c := by
  have ha : 0 < plusPart m c := mul_pos hm (by linarith)
  have hb : 0 ≤ minusPart M c := mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1)
  have hl : -1 < warped m M c := by
    apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg ha hb)).2
    linarith
  unfold worstSq
  rcases le_total 0 (warped m M c) with h|h
  · rw [min_eq_right h]; norm_num
  · rw [min_eq_left h]; nlinarith [mul_pos (show 0<1+warped m M c by linarith)
      (show 0<1-warped m M c by linarith)]

theorem universal_floor {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    4*m*M/(M+m)^2 ≤ worstSq m M c := by
  have h0 : 0 < M+m := by linarith
  have hbase : warped m M 0 = (m-M)/(M+m) := by simp [warped,plusPart,minusPart,add_comm]
  have hmono := warped_mono hm hM le_rfl hc hc1
  rw [hbase] at hmono
  have hle : (m-M)/(M+m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM) h0.le
  have heq : 4*m*M/(M+m)^2 = 1-((m-M)/(M+m))^2 := by
    field_simp [h0.ne']; ring
  rw [heq]; unfold worstSq
  have hnm := le_min hmono hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hnm)
    (show 0≤ -min (warped m M c) 0 - (m-M)/(M+m) by linarith [min_le_right (warped m M c) 0])]

theorem amplification_bound {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c) (hc1 : c≤1) :
    1/worstSq m M c ≤ (M+m)^2/(4*m*M) := by
  have hp := positive_floor hm hM hc hc1
  have h := universal_floor hm hM hc hc1
  have hMp : 0<M := hm.trans_le hM
  have hmM : 0<4*m*M := by positivity
  have h0 : 0 < (M+m)^2 := by positivity
  apply (div_le_div_iff₀ hp hmM).2
  simpa [mul_comm] using (div_le_iff₀ h0).1 h

end
end BudgetDistortion
