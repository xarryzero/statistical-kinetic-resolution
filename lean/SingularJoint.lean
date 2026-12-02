import SingularRecovery
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
open MeasureTheory Set Filter Topology
namespace SingularJoint
open SingularMetric SingularRecovery CubicCone
noncomputable section

def coef1 (l h : ℝ) := k₁ (-2) (-(B l)*h) - k₂ (-2) (-(B l)*h) - 3/2
def coef2 (l h : ℝ) := k₂ (-2) (-(B l)*h) +3
def var (l h e : ℝ) := covariance e (coef1 l h) (coef2 l h) (-2)
def nrm (l h : ℝ) := B l-2*l*h/(1-l)^2
def lower (l h e : ℝ) := (nrm l h)^2 / var l h e

theorem certificate_lower {l h e t : ℝ} (hl : l<1) (hh : h∈Ioc (-(1:ℝ)/2) (1/2))
    (he : 0<e) (he' : e≤1) (hn : 0≤nrm l h) (hv : 0<var l h e) (ht : t∈region l h e) :
    h^4*lower l h e ≤ t := by
  obtain ⟨μ,⟨hm,hs,ha⟩,rfl⟩ := ht
  letI := hm
  let x := ∫ y : ℝ,y ∂μ
  let y := ∫ y : ℝ,y^2 ∂μ
  let z := ∫ y : ℝ,y^3 ∂μ
  have m := measure_certificate (μ:=μ) 0 (-(B l)*h) (d:=-2) (by constructor <;> norm_num)
    ⟨hh.1.le,hh.2⟩ (hs.mono (fun _ hy => ⟨hy.1.le,hy.2⟩)) ha
  change _ ≤ k₁ _ _*x+k₂ _ _*(y-0*z)+k₃ _ _ _*z at m
  have eq := moving_query_value hl h (-2)
  change l*certificate (-2) (-(B l)*h) h-(-(B l)*h)^2= _ at eq
  rw [eq] at m
  have bound : h^2*nrm l h ≤ coef1 l h*x + coef2 l h*(x+y) + (-2)*(3*x/4+3*y/2+z) := by
    dsimp only [coef1,coef2,k₃,nrm,B,SharpTwo.odds] at *
    convert m using 1 <;> ring
  have rr := dual_bound he he' (coef1 l h) (coef2 l h) (-2) x (x+y) (3*x/4+3*y/2+z) hv
  apply le_trans _ rr
  change _ ≤ _ /var l h e
  unfold lower
  rw [mul_div_assoc',div_le_div_iff_of_pos_right hv]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg (sq_nonneg h) hn) bound 2]

theorem var_zero (l : ℝ) : var l 0 0 = 1/16 := by
  unfold var coef1 coef2 covariance k₁ k₂; ring

theorem lower_zero (l : ℝ) : lower l 0 0=16*(B l)^2 := by
  unfold lower nrm; rw [var_zero]; ring

theorem neighborhood {l : ℝ} (hl : 0<l) (hl' : l<1) :
    ∀ᶠ x : ℝ×ℝ in 𝓝 0, x.1∈Ioc (-(1:ℝ)/2) (1/2) ∧
      x.1*V l x.1∈Ioc (-(1:ℝ)/2) (1/2) ∧ 0≤p l x.1 ∧
      0≤1-l-p l x.1 ∧ H (x.1*V l x.1)+1/4≠0 ∧
      0≤nrm l x.1 ∧ 0<var l x.1 x.2 ∧ x.2≤1 := by
  have ht : 0<B l := div_pos hl (sub_pos.mpr hl')
  have pv := (masses_zero hl').1
  have hh : Tendsto (fun x : ℝ×ℝ => x.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have he : Tendsto (fun x : ℝ×ℝ => x.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have hc : ContinuousAt (V l) 0 := by unfold V; fun_prop
  have hu : Tendsto (fun x : ℝ×ℝ => x.1*V l x.1) (𝓝 0) (𝓝 0) := by
    simpa using hh.mul (hc.tendsto.comp hh)
  have hh₀ : Tendsto (fun x : ℝ×ℝ => H (x.1*V l x.1)+1/4) (𝓝 0) (𝓝 (1/4:ℝ)) := by
    convert ((show Continuous H by unfold H; fun_prop).continuousAt.tendsto.comp hu).add_const (1/4) using 1
    norm_num [H]
  have hcP : ContinuousAt (P l) 0 := by
    unfold P H V; fun_prop (disch := norm_num)
  have hP := hcP.tendsto.comp hh
  have hp : Tendsto (fun x : ℝ×ℝ => p l x.1) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def,p] using (hh.pow 2).mul hP
  have hN : ContinuousAt (nrm l) 0 := by unfold nrm; fun_prop
  have hV : ContinuousAt (fun x : ℝ×ℝ => var l x.1 x.2) 0 := by
    unfold var covariance coef1 coef2 k₁ k₂; fun_prop
  filter_upwards [hh.eventually_const_lt (by norm_num : -(1:ℝ)/2<0),
    hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hu.eventually_const_lt (by norm_num : -(1:ℝ)/2<0),
    hu.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hP.eventually_const_lt (by rw [pv]; positivity : 0<P l 0),
    hp.eventually_lt_const (sub_pos.mpr hl'),
    hh₀.eventually_const_lt (by norm_num : (0:ℝ)<1/4),
    (hN.tendsto.comp hh).eventually_const_lt (by simpa [nrm] using ht : 0<nrm l 0),
    hV.tendsto.eventually_const_lt (by change 0<var l 0 0; rw [var_zero]; norm_num),
    he.eventually_lt_const (by norm_num : (0:ℝ)<1)] with x hx₁ hx₂ hy₁ hy₂ hpm hpr hd hn hv he₁
  exact ⟨⟨hx₁,hx₂.le⟩,⟨hy₁,hy₂.le⟩,mul_nonneg (sq_nonneg _) hpm.le,(sub_nonneg.mpr hpr.le),
    hd.ne',hn.le,hv,he₁.le⟩

theorem physical_envelope {l : ℝ} (hl : 0<l) (hl' : l<1) :
    ∀ᶠ x : ℝ×ℝ in 𝓝 0, 0<x.2 → x.1≠0 →
    lower l x.1 x.2 ≤ sInf (region l x.1 x.2)/x.1^4 ∧
    sInf (region l x.1 x.2)/x.1^4 ≤ upper l x.1 x.2 := by
  filter_upwards [neighborhood hl hl'] with x hx
  intro he hnz
  obtain ⟨hh,hu,hp,hq,hd,hn,hv,he'⟩ := hx
  have member := upper_mem (e:=x.2) hl.le hl' hp hq hh hu hd
  have lb := fun t ht => certificate_lower hl' hh he he' hn hv (t:=t) ht
  have hh4 : 0<x.1^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ hnz)
  constructor
  · apply (le_div_iff₀ hh4).2
    rw [mul_comm]; exact le_csInf ⟨_,member⟩ lb
  · apply (div_le_iff₀ hh4).2
    rw [mul_comm]; exact csInf_le ⟨_,lb⟩ member

theorem squared_joint {l : ℝ} (hl : 0<l) (hl' : l<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ×ℝ in 𝓝 0, 0<x.2 → x.1≠0 →
    |sInf (region l x.1 x.2)/x.1^4-16*(B l)^2| ≤ C*(|x.1|+x.2) := by
  have dL : DifferentiableAt ℝ (fun x : ℝ×ℝ => lower l x.1 x.2) 0 := by
    unfold lower
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · unfold nrm; fun_prop
    · apply DifferentiableAt.inv
      · unfold var coef1 coef2 covariance k₁ k₂; fun_prop
      · change var l 0 0≠0
        rw [var_zero]; norm_num
  have dP : DifferentiableAt ℝ (fun x : ℝ×ℝ => P l x.1) 0 := by
    unfold P V H; simp only [div_eq_mul_inv]; fun_prop (disch := norm_num)
  have dU : DifferentiableAt ℝ (fun x : ℝ×ℝ => upper l x.1 x.2) 0 := by
    unfold upper safeCost a b X Y Z p V va vb; simp only [div_eq_mul_inv]; fun_prop (disch := norm_num)
  obtain ⟨c, hc⟩ := dL.isBigO_sub.bound
  obtain ⟨d, hd⟩ := dU.isBigO_sub.bound
  let C := max |c| |d| +1
  have hC : 0<C := by dsimp [C]; linarith [le_max_left |c| |d|,abs_nonneg c]
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hd,physical_envelope hl hl'] with x hLo hUp hEnv
  intro he hh
  obtain ⟨hL,hU⟩ := hEnv he hh
  simp only [Prod.fst_zero,Prod.snd_zero,lower_zero,upper_zero hl',sub_zero,Real.norm_eq_abs] at hLo hUp
  have hnorm : ‖x‖ ≤ |x.1|+x.2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
    exact max_le (by linarith) (by linarith [abs_nonneg x.1])
  have h₁ : c*‖x‖ ≤ C*(|x.1|+x.2) := mul_le_mul (by dsimp [C]; linarith [le_abs_self c,le_max_left |c| |d|]) hnorm (norm_nonneg _) hC.le
  have h₂ : d*‖x‖ ≤ C*(|x.1|+x.2) := mul_le_mul (by dsimp [C]; linarith [le_abs_self d,le_max_right |c| |d|]) hnorm (norm_nonneg _) hC.le
  exact abs_le.mpr ⟨(neg_le_neg h₁).trans ((abs_le.mp hLo).1.trans (sub_le_sub_right hL _)),
    (sub_le_sub_right hU _).trans ((abs_le.mp hUp).2.trans h₂)⟩

theorem joint_physical {l : ℝ} (hl : 0<l) (hl' : l<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ×ℝ in 𝓝 0, 0<x.2 → x.1≠0 →
    |Real.sqrt (sInf (region l x.1 x.2))/(4*B l*x.1^2)-1| ≤ C*(|x.1|+x.2) := by
  obtain ⟨c,hc,hev⟩ := squared_joint hl hl'
  have hB : 0<B l := div_pos hl (sub_pos.mpr hl')
  refine ⟨c/(16*(B l)^2),by positivity,?_⟩
  filter_upwards [hev,neighborhood hl hl'] with x hView hx
  intro he hn
  have h4 : 0<x.1^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ hn)
  let D := sInf (region l x.1 x.2)
  have nn : 0≤D := by
    obtain ⟨hh,hu,hp,hq,hd,_,_,he'⟩ := hx
    apply le_csInf ⟨_,upper_mem (e:=x.2) hl.le hl' hp hq hh hu hd⟩
    rintro t ⟨μ,_,rfl⟩
    obtain ⟨ha,hb⟩ := positive_eigenvalues he he'
    unfold cost rawCost; positivity
  let y := Real.sqrt D/(4*B l*x.1^2)
  have hy : 0≤y := by dsimp [y]; positivity
  have hy2 : y^2=D/x.1^4/(16*(B l)^2) := by
    unfold y; rw [div_pow,Real.sq_sqrt nn]; ring
  have hnrm := hView he hn
  change |D/x.1^4-16*(B l)^2|≤_ at hnrm
  have eq : y^2-1=(D/x.1^4-16*(B l)^2)/(16*(B l)^2) := by
    rw [hy2]; field_simp
  change |y-1|≤_
  have hh : |y-1| ≤ |y^2-1| := by
    rw [show y^2-1=(y-1)*(y+1) by ring,abs_mul,abs_of_pos (by linarith : 0<y+1)]
    nlinarith only [mul_nonneg (abs_nonneg (y-1)) hy]
  apply hh.trans
  rw [eq,abs_div,abs_of_pos (by positivity : 0<16*(B l)^2)]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnrm (by positivity)

end
end SingularJoint