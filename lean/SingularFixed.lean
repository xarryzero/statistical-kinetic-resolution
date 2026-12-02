import SingularBudget
import SingularRates
open MeasureTheory Set Filter Topology
namespace SingularFixed
open SingularMetric SingularBudget SingularRecovery CubicCone
noncomputable section

def zopt (e : ℝ) := if 1≤317*e then 0 else (sv e-2*ss e)/varFace e
def slope (e : ℝ) := if 1≤317*e then -(sv e)/ss e else -2
def G (e : ℝ) := sInf (costs e)
def dVar (e d s : ℝ) := covariance e
  (k₁ d s-k₂ d s+3*d/4) (k₂ d s-3*d/2) d
def low (l e d h : ℝ) := (B l+d*l*h/(1-l)^2)^2/dVar e d (-B l*h)

theorem optimal_pair {e : ℝ} (he : 0<e) :
    0≤zopt e ∧ slope e∈Icc (-(2:ℝ)) 2 ∧
    energy e (1+2*zopt e) (zopt e)=G e ∧
    0<dVar e (slope e) 0 ∧ 1/dVar e (slope e) 0=G e := by
  obtain ⟨hs,hd,hv⟩:=positive he
  have calcV (d : ℝ) : dVar e d 0=su e+2*sv e*d+ss e*d^2 := by
    unfold dVar k₁ k₂
    convert measured_contrasts e 1 d using 1 <;> ring
  by_cases hr : 1≤317*e
  · rw [zopt,slope,if_pos hr,G,(local_opt he hr).csInf_eq,calcV]
    have f : su e+2*sv e*(-sv e/ss e)+ss e*(-sv e/ss e)^2=det e/ss e := by
      field_simp; rw [←det_exact e]; ring
    simp only [if_pos hr]
    rw [f]
    refine ⟨le_rfl,⟨(le_div_iff₀ hs).2 ?_,(div_le_iff₀ hs).2 ?_⟩,?_,by positivity,?_⟩
    · dsimp [ss,sv]; linarith
    · dsimp [ss,sv]; linarith
    · simp [energy]
    · field_simp
  · rw [zopt,slope,if_neg hr,G,(face_opt he (le_of_not_ge hr)).csInf_eq,calcV]
    have f : su e+2*sv e*(-2)+ss e*(-2)^2=varFace e := by unfold varFace; ring
    simp only [if_neg hr]
    rw [f]
    have hz : 0≤sv e-2*ss e := by dsimp [sv,ss]; linarith
    refine ⟨by positivity,by constructor <;> norm_num,?_,hv,rfl⟩
    rw [face_decomposition he]
    have eq : (2*ss e-sv e)*(1+2*((sv e-2*ss e)/varFace e))+
        (su e-2*sv e)*((sv e-2*ss e)/varFace e)=0 := by
      field_simp; unfold varFace; ring
    rw [eq]; ring

theorem lower_bound {l h e t d : ℝ} (hl : l<1) (hh : h∈Ioc (-(1:ℝ)/2) (1/2))
    (he : 0<e) (he' : e≤1) (hd : d∈Icc (-2:ℝ) 2)
    (hn : 0≤B l+d*l*h/(1-l)^2) (hv : 0<dVar e d (-B l*h)) (ht : t∈region l h e) :
    h^4*low l e d h ≤ t := by
  obtain ⟨μ,⟨hm,hs,ha⟩,rfl⟩ := ht
  letI := hm
  let x := ∫ y : ℝ,y ∂μ
  let y := ∫ y : ℝ,y^2 ∂μ
  let z := ∫ y : ℝ,y^3 ∂μ
  let s := -(B l)*h
  have m := measure_certificate (μ:=μ) 0 s hd ⟨hh.1.le,hh.2⟩
    (hs.mono (fun _ hy => ⟨hy.1.le,hy.2⟩)) ha
  change _ ≤ k₁ _ _*x+k₂ _ _*(y-0*z)+k₃ _ _ _*z at m
  have eq := moving_query_value hl h d
  change l*certificate d s h-s^2= _ at eq
  rw [eq] at m
  have bound : h^2*(B l+d*l*h/(1-l)^2) ≤
      (k₁ d s-k₂ d s+3*d/4)*x + (k₂ d s-3*d/2)*(x+y) + d*(3*x/4+3*y/2+z) := by
    dsimp only [k₃,B,SharpTwo.odds] at *
    convert m using 1 <;> ring
  have rr := dual_bound he he' (k₁ d s-k₂ d s+3*d/4) (k₂ d s-3*d/2) d x (x+y) (3*x/4+3*y/2+z) hv
  apply le_trans _ rr
  change _ ≤ _ /dVar e d s
  unfold low
  rw [mul_div_assoc',div_le_div_iff_of_pos_right hv]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg (sq_nonneg h) hn) bound 2]

def atoms (l h p u : ℝ) := ENNReal.ofReal l • Measure.dirac h +
    ENNReal.ofReal (1-l-p) • Measure.dirac (u) +
    ENNReal.ofReal (p) • Measure.dirac (1/2:ℝ)

theorem atoms_ok {l h p u : ℝ} (hl : 0≤l) (hp : 0≤p) (hq : 0≤1-l-p)
    (hh : h∈Ioc (-(1:ℝ)/2) (1/2)) (hu : u∈Ioc (-(1:ℝ)/2) (1/2)) :
    feasible l h (atoms l h p u) := by
  have h12 : 0≤l+(1-l-p) := add_nonneg hl hq
  constructor
  · constructor
    simp only [atoms,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one,← ENNReal.ofReal_add hl hq,← ENNReal.ofReal_add h12 hp]
    rw [show l+(1-l-p)+p=1 by ring]; simp
  constructor
  · rw [atoms,ae_add_measure_iff,ae_add_measure_iff]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) <;>
      simp only [ae_dirac_eq,Filter.eventually_pure] <;> first | exact hh | exact hu | constructor <;> norm_num
  · have df (w z : ℝ) : (ENNReal.ofReal w • Measure.dirac z) {h} ≠ ⊤ := by
      by_cases hz : z=h <;> simp [Measure.smul_apply, Measure.dirac_apply',measurableSet_singleton,hz]
    rw [measureReal_def,atoms,Measure.add_apply,Measure.add_apply]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨df _ _,df _ _⟩) (df _ _),
      ENNReal.toReal_add (df _ _) (df _ _)]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_singleton _),smul_eq_mul,
      mul_one,ENNReal.toReal_ofReal hl]
    linarith only [@ENNReal.toReal_nonneg ((ENNReal.ofReal (1-l-p))*(Measure.dirac (u)) {h}),
      @ENNReal.toReal_nonneg ((ENNReal.ofReal (p))*(Measure.dirac (1/2:ℝ)) {h})]

theorem atoms_integral {l h p u : ℝ} (hl : 0≤l) (hp : 0≤p) (hq : 0≤1-l-p) (f : ℝ→ℝ) :
    (∫ y,f y ∂atoms l h p u)=l*f h+(1-l-p)*f (u)+p*f (1/2) := by
  have int (w z : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac (f:=f) (a:=z)).smul_measure (by simp)
  rw [atoms,integral_add_measure ((int _ _).add_measure (int _ _)) (int _ _),
    integral_add_measure (int _ _) (int _ _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal hp]


def pscale (l z : ℝ) := 8*B l*z
def vfree (l x z h : ℝ) := (-l+h*(B l*x-pscale l z/2))/(1-l-h^2*pscale l z)
def yfree (l x z h : ℝ) := l+(1-l-h^2*pscale l z)*(vfree l x z h)^2+pscale l z/4
def zfree (l x z h : ℝ) := l*h+(1-l-h^2*pscale l z)*h*(vfree l x z h)^3+pscale l z/8
def Up (l e x z h : ℝ) := cost e (B l*x) (yfree l x z h) (zfree l x z h)

theorem homog (e d x y z : ℝ) :
    cost e (d*x) (d*y) (d*z)=d^2*cost e x y z := by
  unfold cost rawCost a b g; ring

theorem free_cost {e : ℝ} (he : 0<e) (he' : e≤1) (y z : ℝ) :
    cost e (free e y z) y z=energy e y z := by
  obtain ⟨ha,hb⟩ := positive_eigenvalues he he'
  obtain ⟨_,hd,_⟩ := positive he
  unfold cost rawCost a b g energy free
  field_simp [ha.ne',hb.ne',hd.ne',he.ne']; unfold va vb ss sv su det; ring

theorem fixed_upper {l h e x z : ℝ} (hl : 0≤l)
    (hp : 0≤h^2*pscale l z) (hq : 0<1-l-h^2*pscale l z)
    (hh : h∈Ioc (-(1:ℝ)/2) (1/2)) (hu : h*vfree l x z h∈Ioc (-(1:ℝ)/2) (1/2)) :
    h^4*Up l e x z h∈region l h e := by
  refine ⟨atoms l h (h^2*pscale l z) (h*vfree l x z h),atoms_ok hl hp hq.le hh hu,?_⟩
  rw [atoms_integral hl hp hq.le,atoms_integral hl hp hq.le,atoms_integral hl hp hq.le]
  have h₁ : l*h+(1-l-h^2*pscale l z)*(h*vfree l x z h)+h^2*pscale l z*(1/2)=h^2*(B l*x) := by
    unfold vfree; field_simp [hq.ne']; ring
  have h₂ : l*h^2+(1-l-h^2*pscale l z)*(h*vfree l x z h)^2+h^2*pscale l z*(1/2)^2=h^2*yfree l x z h := by unfold yfree; ring
  have h₃ : l*h^3+(1-l-h^2*pscale l z)*(h*vfree l x z h)^3+h^2*pscale l z*(1/2)^3=h^2*zfree l x z h := by unfold zfree; ring
  simp only at *
  rw [h₁,h₂,h₃,homog]; unfold Up; ring

theorem base_eq {l e : ℝ} (hl : l<1) (he : 0<e) (he' : e≤1) (z : ℝ) :
    Up l e (free e (1+2*z) z) z 0=(B l)^2*energy e (1+2*z) z := by
  have ne : 1-l≠0 := (sub_pos.mpr hl).ne'
  have hy (x : ℝ) : yfree l x z 0 = B l*(1+2*z) := by
    unfold yfree vfree pscale B; simp only [ne_eq,zero_mul,zero_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero,add_zero,sub_zero]; field_simp; ring
  have hz (x : ℝ) : zfree l x z 0 = B l*z := by unfold zfree pscale; ring
  unfold Up; rw [hy,hz,homog,free_cost he he']

/-- Fixed-covariance collision constant in the original three exponential measurements. -/
theorem raw_fixed {l e : ℝ} (hl : 0<l) (hl' : l<1) (he : 0<e) (he' : e≤1) :
    Tendsto (fun h : ℝ => sInf (SingularRates.rates l h e)/h^4)
      (𝓝[≠] 0) (𝓝 ((B l)^2*G e)) := by
  obtain ⟨hz,hd,heg,hvar,hrec⟩:=optimal_pair he
  let z:=zopt e
  let d:=slope e
  let x:=free e (1+2*z) z
  have hbeta : 0<B l := div_pos hl (sub_pos.mpr hl')
  have hp0 : 0≤pscale l z := by dsimp [pscale,z]; positivity
  have hq0 : 0<1-l := sub_pos.mpr hl'
  have hnq : 1-l-(0:ℝ)^2*pscale l z≠0 := by simpa using hq0.ne'
  have hV : ContinuousAt (vfree l x z) 0 := by unfold vfree; fun_prop (disch := assumption)
  have hU : ContinuousAt (Up l e x z) 0 := by unfold Up cost rawCost a b g yfree zfree; fun_prop
  have hD : ContinuousAt (fun h : ℝ => dVar e d (-(B l)*h)) 0 := by
    unfold dVar covariance k₁ k₂; fun_prop
  have den : 0<dVar e d (-(B l)*0) := by simpa [d] using hvar
  have hL : ContinuousAt (low l e d) 0 := by
    unfold low; apply ContinuousAt.div _ hD den.ne'; fun_prop
  have zerL : low l e d 0=(B l)^2*G e := by
    simp only [low,mul_zero,zero_div,add_zero]
    rw [←hrec]; ring
  have zerU : Up l e x z 0=(B l)^2*G e := (base_eq hl' he he' z).trans (by rw [←heg])
  have hLL : Tendsto (low l e d) (𝓝[≠] 0) (𝓝 ((B l)^2*G e)) := zerL ▸ hL.continuousWithinAt.tendsto
  have hUU : Tendsto (Up l e x z) (𝓝[≠] 0) (𝓝 ((B l)^2*G e)) := zerU ▸ hU.continuousWithinAt.tendsto
  have hq : ContinuousAt (fun h : ℝ => 1-l-h^2*pscale l z) 0 := by fun_prop
  have hn : ContinuousAt (fun h : ℝ => B l+d*l*h/(1-l)^2) 0 := by fun_prop
  have hnode : Tendsto (fun h : ℝ => h*vfree l x z h) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x:=𝓝 (0:ℝ))).mul hV.tendsto
  have ev : ∀ᶠ h : ℝ in 𝓝 0, h≠0 →
      low l e d h ≤ sInf (SingularRates.rates l h e)/h^4 ∧
        sInf (SingularRates.rates l h e)/h^4 ≤ Up l e x z h := by
    filter_upwards [eventually_gt_nhds (by norm_num : -(1:ℝ)/2<0),
      eventually_lt_nhds (by norm_num : (0:ℝ)<1/2),
      hnode.eventually_const_lt (by norm_num : -(1:ℝ)/2<0),
      hnode.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      hq.tendsto.eventually_const_lt (by simpa using hq0 : 0<1-l-(0:ℝ)^2*pscale l z),
      hn.tendsto.eventually_const_lt (by simpa using hbeta : 0<B l+d*l*0/(1-l)^2),
      hD.tendsto.eventually_const_lt den] with h hh₁ hh₂ hu₁ hu₂ hremain hnum hden
    intro hne
    have hh : h∈Ioc (-(1:ℝ)/2) (1/2) := ⟨hh₁,hh₂.le⟩
    have hu : h*vfree l x z h∈Ioc (-(1:ℝ)/2) (1/2) := ⟨hu₁,hu₂.le⟩
    have mem := fixed_upper (e:=e) hl.le (mul_nonneg (sq_nonneg h) hp0) hremain hh hu
    have lb := fun t ht => lower_bound hl' hh he he' hd hnum.le hden (t:=t) ht
    have h4 : 0<h^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ hne)
    rw [SingularRates.region_eq _ _ _ hh]
    constructor
    · apply (le_div_iff₀ h4).2; rw [mul_comm]; exact le_csInf ⟨_,mem⟩ lb
    · apply (div_le_iff₀ h4).2; rw [mul_comm]; exact csInf_le ⟨_,lb⟩ mem
  have ev' := (eventually_nhdsWithin_iff.mpr ev)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLL hUU (ev'.mono fun _ h => h.1) (ev'.mono fun _ h => h.2)

end
end SingularFixed