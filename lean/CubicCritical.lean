import CubicAttainment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter Topology
noncomputable section
namespace CubicCritical

def S (β h x : ℝ) := -β+h^2*x
def M2 (t β h x : ℝ) := t+(1-t)*(S β h x)^2
def M3 (t β h x : ℝ) := t+(1-t)*(S β h x)^3
def N (t β l h x : ℝ) :=
  let v := S β h x
  (-2*v/l)*(M2 t β h x-h/l*M3 t β h x)+(l+2*h*v)*M3 t β h x
def D (β l h x : ℝ) :=
  let v := S β h x
  let s := h*v
  (-2*v/l)*(h*(l^2-s^2)-h/l*(l^3-s^3))+(l+2*s)*(l^3-s^3)
def P (t β l h x : ℝ) := -N t β l h x/D β l h x
def leading (β l : ℝ) := -β*(1+7*β)/l^3
def Q2 (t β l h x p : ℝ) :=
  let s := h*S β h x
  M2 t β h x+h*p*(l^2-s^2)-h/l*(M3 t β h x+p*(l^3-s^3))
def Q3 (t β l h x p : ℝ) :=
  let s := h*S β h x
  h*(M3 t β h x+p*(l^3-s^3))-Q2 t β l h x p/l
def F (t β l h x p : ℝ) :=
  let v := S β h x
  (1-t)*x+p*(l-h*v)+2*v*Q2 t β l h x p+3*h*v^2*Q3 t β l h x p

theorem base {t β l : ℝ} (odds : (1-t)*β=t) (half : l^2=1/4) (x : ℝ) :
    M2 t β 0 x=β ∧ M3 t β 0 x=β*(1-β) ∧ D β l 0 x=l^4 ∧
      N t β l 0 x= -leading β l*l^4 ∧
      ∀p,F t β l 0 x p=(1-t)*x+p*l-2*β^2 := by
  have ln : l≠0 := by intro e;rw [e] at half;norm_num at half
  have b2 : M2 t β 0 x=β := by simp [M2,S];linear_combination (β-1)*odds
  have b3 : M3 t β 0 x=β*(1-β) := by simp [M3,S];linear_combination -(β^2-β+1)*odds
  refine ⟨b2,b3,by simp [D,S];ring,?_,?_⟩
  · simp only [N,S,zero_pow (by decide : 2≠0),zero_mul,add_zero,b2,b3,zero_div,mul_zero,sub_zero,zero_add]
    unfold leading
    field_simp [ln]
    linear_combination (-8*β^2*l^3)*half
  · intro p
    simp [F,Q2,Q3,S,b2,b3]
    ring

/-- A compact strip gives one bound valid for every allowed companion
coordinate, without assuming any rate of convergence of the chosen root. -/
theorem strip (f : ℝ×ℝ→ℝ) (cd : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃C : ℝ,0<C ∧ ∀h x : ℝ,|h|≤1 → x∈Icc a b → |f (h,x)-f (0,x)|≤C*|h| := by
  let K := Icc (-(1:ℝ)) 1 ×ˢ Icc a b
  have kc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have dc : Continuous (fderiv ℝ f) := cd.continuous_fderiv (by norm_num)
  obtain ⟨B,bd⟩ := kc.exists_bound_of_continuousOn dc.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro h x hh hx
  have est := cv.norm_image_sub_le_of_norm_fderiv_le (fun y _=>(cd.differentiable (by norm_num) y))
    bd (show (0,x)∈K from ⟨⟨by norm_num,by norm_num⟩,hx⟩)
    (show (h,x)∈K from ⟨abs_le.mp hh,hx⟩)
  have nn : ‖((h,x)-(0,x):ℝ×ℝ)‖=|h| := by simp [Prod.norm_def,Real.norm_eq_abs]
  rw [nn,Real.norm_eq_abs] at est
  exact est.trans (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self B]) (abs_nonneg _))

theorem regularity (t β l : ℝ) :
    ContDiff ℝ 1 (fun z : ℝ×ℝ => D β l z.1 z.2) ∧
    ContDiff ℝ 1 (fun z : ℝ×ℝ => N t β l z.1 z.2) := by
  have cc (c : ℝ) : ContDiff ℝ 1 (fun _:ℝ×ℝ=>c) := contDiff_const
  have h : ContDiff ℝ 1 (fun z : ℝ×ℝ=>z.1) := contDiff_fst
  have x : ContDiff ℝ 1 (fun z : ℝ×ℝ=>z.2) := contDiff_snd
  have v := (cc (-β)).add ((h.pow 2).mul x)
  have s := h.mul v
  have m2 := (cc t).add ((cc (1-t)).mul (v.pow 2))
  have m3 := (cc t).add ((cc (1-t)).mul (v.pow 3))
  have av := ((cc (-2)).mul v).mul (cc l⁻¹)
  have ax := (cc l).add ((cc 2).mul s)
  have d2 := (cc (l^2)).sub (s.pow 2)
  have d3 := (cc (l^3)).sub (s.pow 3)
  constructor
  · simpa only [D,S,div_eq_mul_inv,mul_assoc] using
      (av.mul ((h.mul d2).sub ((h.mul (cc l⁻¹)).mul d3))).add (ax.mul d3)
  · simpa only [N,M2,M3,S,div_eq_mul_inv,mul_assoc] using
      (av.mul (m2.sub ((h.mul (cc l⁻¹)).mul m3))).add (ax.mul m3)

theorem mass_error {t β l : ℝ} (odds : (1-t)*β=t) (half : l^2=1/4) (a b : ℝ) :
    ∃C δ : ℝ,0<C ∧ 0<δ ∧ ∀h x : ℝ, |h|≤δ → x∈Icc a b →
      0<D β l h x ∧ |P t β l h x - leading β l|≤C*|h| ∧
      |h^3*P t β l h x-leading β l*h^3|≤C*|h|^4 := by
  let c := leading β l
  have ln : l≠0 := by intro e;rw [e] at half;norm_num at half
  have lp : 0<l^4 := by positivity
  obtain ⟨B,bp,db⟩ := strip (fun z=>D β l z.1 z.2) (regularity t β l).1 a b
  obtain ⟨A,ap,nb⟩ := strip (fun z=>N t β l z.1 z.2+c*D β l z.1 z.2)
    ((regularity t β l).2.add (contDiff_const.mul (regularity t β l).1)) a b
  let δ := min 1 (l^4/(2*B))
  let K := 2*A/l^4
  refine ⟨K,δ,by dsimp [K];positivity,lt_min zero_lt_one (by positivity),?_⟩
  intro h x hh hx
  have small := hh.trans (min_le_left 1 _)
  have base0 := base odds half x
  have dd := db h x small hx
  have ee := nb h x small hx
  dsimp only at dd ee
  rw [base0.2.2.1] at dd
  rw [base0.2.2.1,base0.2.2.2.1,show -leading β l*l^4+c*l^4=0 by dsimp [c];ring,sub_zero] at ee
  have tiny := (le_div_iff₀ (show 0<2*B by positivity)).mp (hh.trans (min_le_right 1 _))
  have dl := (abs_le.mp dd).1
  have dl' : l^4/2≤D β l h x := by linarith
  have dp : 0<D β l h x := by linarith
  have ratio : P t β l h x-c= -(N t β l h x+c*D β l h x)/D β l h x := by unfold P;field_simp;ring
  have err : |P t β l h x-c|≤K*|h| := by
    rw [ratio,abs_div,abs_neg,abs_of_pos dp,div_le_iff₀ dp]
    apply ee.trans
    have kpos : 0<K := by dsimp [K];positivity
    calc
      A*|h| = (K*|h|)*(l^4/2) := by dsimp [K];field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dl' (mul_nonneg kpos.le (abs_nonneg _))
  refine ⟨dp,err,?_⟩
  rw [show h^3*P t β l h x-leading β l*h^3=h^3*(P t β l h x-c) by dsimp [c];ring,abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_left err (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)

end CubicCritical
#print axioms CubicCritical.mass_error




