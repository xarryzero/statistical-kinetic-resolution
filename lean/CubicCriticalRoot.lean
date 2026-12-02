import CubicCritical
import Mathlib.Topology.Order.IntermediateValue
open Set Filter Topology
noncomputable section
namespace CubicCriticalRoot
open CubicCritical

theorem root {t β l : ℝ} (la : t<1) (odds : (1-t)*β=t) (half : l^2=1/4) :
    ∃B C : ℝ,0<B ∧ 0<C ∧ ∀ᶠh : ℝ in 𝓝 0,
      ∃x : ℝ, |x|≤B ∧ 0<D β l h x ∧ F t β l h x (P t β l h x)=0 ∧
      |P t β l h x-leading β l|≤C*|h| ∧
      |h^3*P t β l h x-leading β l*h^3|≤C*|h|^4 := by
  let c := leading β l
  let u := (2*β^2-c*l)/(1-t)
  let a := u-1
  let b := u+1
  have pos := sub_pos.mpr la
  have normu : (1-t)*u=2*β^2-c*l := by dsimp [u];field_simp
  have n : l≠0 := by intro e;rw [e] at half;norm_num at half
  have lp : 0<l^4 := by positivity
  have val (x : ℝ) : P t β l 0 x=c := by
    unfold P;rw [(base odds half x).2.2.1,(base odds half x).2.2.2.1];dsimp [c];field_simp
  let G := fun h x => F t β l h x (P t β l h x)
  have continuousG (h x : ℝ) (nz : D β l h x≠0) : ContinuousAt (fun z : ℝ×ℝ=>G z.1 z.2) (h,x) := by
    have cp : ContinuousAt (fun z : ℝ×ℝ=>P t β l z.1 z.2) (h,x) := ((regularity t β l).2.continuous.continuousAt.neg).div ((regularity t β l).1.continuous.continuousAt) nz
    simp only [G,F,Q3,Q2,M2,M3,S,div_eq_mul_inv]
    fun_prop
  have nz0 (x : ℝ) : D β l 0 x≠0 := ((base odds half x).2.2.1.trans_ne lp.ne')
  have ct0 (x : ℝ) : ContinuousAt (fun h=>G h x) 0 := (continuousG 0 x (nz0 x)).comp_of_eq
    (continuous_id.prodMk continuous_const).continuousAt rfl
  have zero (x : ℝ) : G 0 x=(1-t)*x+c*l-2*β^2 := by
    change F t β l 0 x (P t β l 0 x)=_;rw [val];exact (base odds half x).2.2.2.2 _
  have neg : G 0 a<0 := by rw [zero];dsimp [a];nlinarith only [normu,pos]
  have plus : 0<G 0 b := by rw [zero];dsimp [b];nlinarith only [normu,pos]
  obtain ⟨C,δ,cp,dp,err⟩ := mass_error odds half a b
  refine ⟨|u|+2,C,by positivity,cp,?_⟩
  have ev : ∀ᶠh : ℝ in 𝓝 0, |h|≤δ := eventually_of_mem (Ioo_mem_nhds (neg_neg_of_pos dp) dp)
    (fun _ hh=>abs_le.mpr ⟨hh.1.le,hh.2.le⟩)
  filter_upwards [ev,(ct0 a).tendsto.eventually_lt_const neg,(ct0 b).tendsto.eventually_const_lt plus] with h small ea eb
  have cx : ContinuousOn (G h) (Icc a b) := by
    intro x hx
    exact ((continuousG h x (err h x small hx).1.ne').comp_of_eq
      (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (show a≤b by dsimp [a,b];linarith) cx ⟨ea.le,eb.le⟩
  have bx : |x|≤|u|+2 := by
    dsimp [a,b] at hx
    rw [abs_le];constructor <;> linarith [hx.1,hx.2,le_abs_self u,neg_abs_le u]
  exact ⟨x,bx,(err h x small hx).1,eq,(err h x small hx).2⟩

end CubicCriticalRoot
#print axioms CubicCriticalRoot.root

