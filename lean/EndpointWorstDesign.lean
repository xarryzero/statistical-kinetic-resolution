import EndpointRaw
import EndpointBoundary
open scoped BigOperators InnerProductSpace Topology
open Set Filter EndpointRaw EndpointPhysical EndpointAperture EndpointProjection EndpointSubgrid
noncomputable section
namespace EndpointWorstDesign
variable {N : Type*} [Fintype N]
def precision (p t : N → ℝ) (i : N) := Real.sqrt (p i)/t i
def mean (p f : N → ℝ) := ∑ i,p i*f i
def cov (p f g : N → ℝ) := mean p (fun i => f i*g i)-mean p f*mean p g
def centered (p f : N → ℝ) : EuclideanSpace ℝ N := vec (fun i => Real.sqrt (p i)*(f i-mean p f))

theorem cross (p f g : N → ℝ) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) :
    ⟪centered p f,centered p g⟫_ℝ=cov p f g := by
  rw [PiLp.inner_apply]
  change ∑ i,(Real.sqrt (p i)*(g i-mean p g))*(Real.sqrt (p i)*(f i-mean p f))=_
  have h (i : N) : (Real.sqrt (p i)*(g i-mean p g))*(Real.sqrt (p i)*(f i-mean p f)) =
      p i*(f i*g i)-(mean p f)*(p i*g i)-(mean p g)*(p i*f i)+(mean p f*mean p g)*p i := by
    have e := Real.mul_self_sqrt (hp i); linear_combination (g i-mean p g)*(f i-mean p f)*e
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [cov,h1,mean]; ring

omit [Fintype N] in
theorem low {p t : N → ℝ} (ht : ∀ i,t i≠0) (i : N) (j : Fin 1) :
    lower 1 t (precision p t) i j=Real.sqrt (p i) := by
  have e : j=0 := Subsingleton.elim _ _
  subst j; simp [lower,precision,EndpointAnchored.a,ht]

theorem normal {p t : N → ℝ} (ht : ∀ i,t i≠0) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) :
    (lower 1 t (precision p t)).transpose*lower 1 t (precision p t)=1 := by
  ext i j; have a : i=0 := Subsingleton.elim _ _; have b : j=0 := Subsingleton.elim _ _; subst i; subst j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,low ht,Real.mul_self_sqrt (hp _)]
  simpa using h1

theorem weighted_project {p t f : N → ℝ} (ht : ∀ i,t i≠0) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1)
    (X : Matrix N (Fin 1) ℝ) (hx : ∀i,X i 0=Real.sqrt (p i)*f i) :
    vec (fun i => EndpointProjection.residual (lower 1 t (precision p t)) X i 0)=centered p f := by
  ext i
  change EndpointProjection.residual (lower 1 t (precision p t)) X i 0=Real.sqrt (p i)*(f i-mean p f)
  simp only [EndpointProjection.residual,EndpointProjection.coeff,normal ht hp h1,inv_one,
    Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,low ht,hx,Fin.sum_univ_one,
    ←mul_assoc,Real.mul_self_sqrt (hp _)]
  unfold mean; ring

theorem centre {p t : N → ℝ} (ht : ∀ i,t i≠0) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) :
    phys 1 t (precision p t) 1=centered p (fun i => t i/2) := by
  apply weighted_project ht hp h1
  intro i; simp [values,rawValue,precision,EndpointAnchored.a,Nat.factorial]; field_simp [ht i]; ring

theorem fast {p t : N → ℝ} (ht : ∀ i,t i≠0) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) :
    phys 1 t (precision p t) 0=centered p (fun i => -(t i)⁻¹) := by
  apply weighted_project ht hp h1
  intro i; simp [values,rawValue,precision,EndpointWitness.response,Real.zero_rpow (ht i),div_eq_mul_inv]

def times (b : ℝ) : Fin 3→ℝ := ![b⁻¹,1,b]
def mass (b : ℝ) : Fin 3→ℝ := ![b⁻¹,1-2*b⁻¹,b⁻¹]
def mu (b : ℝ) := 2-2/b+1/b^2
def nu (b : ℝ) := b+1-2/b+1/b^3
def V (b : ℝ) := nu b-(mu b)^2
def A (b : ℝ) := (mu b)^2-1
def R (b : ℝ) := A b/V b

theorem mass_pos {b : ℝ} (hb : 2<b) (i : Fin 3) : 0<mass b i := by
  have bp : 0<b := by linarith
  fin_cases i <;> simp [mass,inv_pos.mpr bp]
  rw [←div_eq_mul_inv]; exact (div_lt_one bp).mpr hb

theorem mass_one (b : ℝ) : ∑ i,mass b i=1 := by rw [Fin.sum_univ_three]; simp [mass];ring
theorem times_pos {b : ℝ} (hb : 2<b) (i : Fin 3) : 0<times b i := by
  have bp : 0<b := by linarith
  fin_cases i <;> simp [times,bp]

theorem times_strict {b : ℝ} (hb : 2<b) : StrictMono (times b) := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> simp [times]
  · exact inv_lt_one_of_one_lt₀ (by linarith)
  · linarith

theorem moments {b : ℝ} (hb : 2<b) :
    let p := mass b
    let t := times b
    cov p (fun i => t i/2) (fun i => -(t i)⁻¹)=A b/2 ∧
    cov p (fun i => t i/2) (fun i => t i/2)=V b/4 ∧
    cov p (fun i => -(t i)⁻¹) (fun i => -(t i)⁻¹)=V b := by
  have bz : b≠0 := by linarith
  dsimp only
  simp only [cov,mean,Fin.sum_univ_three,times,mass,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Matrix.cons_val_two,inv_inv,inv_one,A,V,mu,nu]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring


theorem small_pair {b : ℝ} (hb : 2<b) :
    pair (phys 1 (times b) (precision (mass b) (times b))) 1 0=R b := by
  let p:=mass b
  let t:=times b
  let f:=fun i => t i/2
  let g:=fun i => -(t i)⁻¹
  have hp : ∀i,0≤p i := fun i => (mass_pos hb i).le
  have ht : ∀i,t i≠0 := fun i => (times_pos hb i).ne'
  have E := moments hb
  change cov p f g=A b/2 ∧ cov p f f=V b/4 ∧ cov p g g=V b at E
  have FF : ‖centered p f‖^2=V b/4 := by rw [←real_inner_self_eq_norm_sq,cross p f f hp (mass_one b),E.2.1]
  have GG : ‖centered p g‖^2=V b := by rw [←real_inner_self_eq_norm_sq,cross p g g hp (mass_one b),E.2.2]
  have H : ‖centered p f‖*‖centered p g‖=V b/2 := by
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by rw [←GG]; positivity)).mp
    rw [mul_pow,FF,GG]; ring
  rw [pair_formula,gram,centre ht hp (mass_one b),fast ht hp (mass_one b)]
  change ⟪centered p f,centered p g⟫_ℝ / (‖centered p f‖*‖centered p g‖)=_
  rw [cross p f g hp (mass_one b),E.1,H]; simp [R,div_div_div_cancel_right₀]

def fm (x : ℝ) := 2-2*x+x^2
def fv (x : ℝ) := 1+x-2*x^2+x^4-x*(fm x)^2

theorem scaled {b : ℝ} (hb : b≠0) : b*R b = ((fm b⁻¹)^2-1)/fv b⁻¹ := by
  have h : fm b⁻¹=mu b := by simp [fm,mu,div_eq_mul_inv]
  have h' : fv b⁻¹=V b/b := by rw [fv,h,V,nu]; field_simp [hb];ring
  rw [h,h',R,A]; simp only [div_div_eq_mul_div]; ring

theorem r_limit : Tendsto R atTop (𝓝 0) ∧ Tendsto (fun b => b*R b) atTop (𝓝 3) := by
  have hi : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc : Continuous (fun x : ℝ => (fm x)^2-1) := by unfold fm; fun_prop
  have hd : Continuous fv := by unfold fv fm; fun_prop
  have hz : fv 0≠0 := by norm_num [fv,fm]
  have law := ((hc.tendsto 0).div (hd.tendsto 0) hz).comp hi
  have eq : (fun b : ℝ => b*R b) =ᶠ[atTop] (fun b => ((fm b⁻¹)^2-1)/fv b⁻¹) :=
    (eventually_gt_atTop (0:ℝ)).mono fun b hh => scaled hh.ne'
  have lim : Tendsto (fun b : ℝ => b*R b) atTop (𝓝 3) := by
    apply Tendsto.congr' eq.symm
    convert law using 1; norm_num [fm,fv]
  refine ⟨?_,lim⟩
  have eq' : (fun b : ℝ => b⁻¹*(b*R b)) =ᶠ[atTop] R :=
    (eventually_gt_atTop (0:ℝ)).mono fun b hh => by simp [←mul_assoc,hh.ne']
  simpa using (hi.mul lim).congr' eq'


def aperture {n : ℕ} (m : ℕ) (t sc : Fin n→ℝ) (T : ℝ) :=
  min (pair (phys m t sc) 1 0) (pair (phys m t sc) 1 T)

def apertures : Set ℝ := {a | ∃ (n m : ℕ) (t sc : Fin n→ℝ) (T : ℝ), Even (m+1) ∧
    m+1≤n ∧ StrictMono t ∧ (∀i,0<t i) ∧ (∀i,0<sc i) ∧ 1<T ∧ a=aperture m t sc T}

theorem admissible {a : ℝ} (ha : a∈apertures) : 0<a ∧ a≤1 := by
  rcases ha with ⟨n,m,t,sc,T,hm,dim,ht,hp,hw,hT,rfl⟩
  unfold aperture
  rw [pair_comm _ 1 0]
  rcases dim.eq_or_lt with h|h
  · have eq : Fintype.card (Fin n)=m+1 := by simp [h]
    rw [EndpointBoundary.raw_minimal_cosine hm ht.injective hp hw eq le_rfl zero_le_one,
      EndpointBoundary.raw_minimal_cosine hm ht.injective hp hw eq zero_le_one (by linarith)]
    norm_num
  · have hdim : m+2≤Fintype.card (Fin n) := by simp;omega
    have h₁ := EndpointBoundary.fixed_strict hm ht.injective hp hw hdim (x:=0) le_rfl zero_lt_one
    have h₂ := EndpointBoundary.fixed_strict hm ht.injective hp hw hdim (x:=1) zero_le_one hT
    exact ⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2.le⟩

def family (b : ℝ) := aperture 1 (times b) (precision (mass b) (times b)) 2

theorem family_mem {b : ℝ} (hb : 2<b) : family b∈apertures :=
  ⟨3,1,times b,precision (mass b) (times b),2,by decide,by decide,times_strict hb,
    times_pos hb,fun i => div_pos (Real.sqrt_pos.mpr (mass_pos hb i)) (times_pos hb i),by norm_num,rfl⟩

theorem family_limit : Tendsto family atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r_limit.1
  · exact (eventually_gt_atTop (2:ℝ)).mono fun _ h => (admissible (family_mem h)).1.le
  · exact (eventually_gt_atTop (2:ℝ)).mono fun _ h => (min_le_left _ _).trans (small_pair h).le

theorem zero_aperture : IsGLB apertures 0 := by
  constructor
  · exact fun _ h => (admissible h).1.le
  · intro x hx; exact ge_of_tendsto family_limit ((eventually_gt_atTop (2:ℝ)).mono fun b h => hx (family_mem h))

open BudgetDistortion

theorem all_designs {K : ℝ} (hK : 1≤K) :
    IsLUB ((fun a => 1/worstSq 1 K a) '' apertures) ((K+1)^2/(4*K)) := by
  have Kp : 0<K := by linarith
  have den : plusPart 1 0 + minusPart K 0 ≠0 := by simp [plusPart,minusPart]; linarith
  have w : ContinuousAt (warped 1 K) 0 := by
    unfold warped
    apply ContinuousAt.div
    · unfold plusPart minusPart; fun_prop
    · unfold plusPart minusPart; fun_prop
    · exact den
  have ws : ContinuousAt (worstSq 1 K) 0 := by
    unfold worstSq
    exact continuousAt_const.sub ((w.min continuousAt_const).pow 2)
  have W : worstSq 1 K 0=4*K/(K+1)^2 := by
    have s : (1-K)/(1+K)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [worstSq,warped,plusPart,minusPart,add_zero,sub_zero,mul_one]
    rw [min_eq_left s]; field_simp;ring
  have nz : worstSq 1 K 0≠0 := by rw [W]; positivity
  have lim := (continuousAt_const (y:=(1:ℝ))).div ws nz
  have hlim : Tendsto (fun b => 1/worstSq 1 K (family b)) atTop (𝓝 ((K+1)^2/(4*K))) := by
    convert lim.tendsto.comp family_limit using 1
    change 𝓝 ((K+1)^2/(4*K))=𝓝 (1/worstSq 1 K 0); rw [W];simp
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    simpa using amplification_bound (m:=1) zero_lt_one hK (admissible ha).1.le (admissible ha).2
  · intro z hz
    exact le_of_tendsto hlim ((eventually_gt_atTop (2:ℝ)).mono fun b hh => hz ⟨_,family_mem hh,rfl⟩)


theorem finite_strict {K c : ℝ} (hK : 1<K) (hc : c∈apertures) :
    1/worstSq 1 K c < (K+1)^2/(4*K) := by
  have P:0<K := by linarith
  obtain ⟨c0,c1⟩ := admissible hc
  have D : 0<1*(1+c)+K*(1-c) := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg P.le (by linarith))
  have K1 : 0<K+1 := by linarith
  have H : (1-K)/(K+1)<warped 1 K c := by
    apply (div_lt_div_iff₀ K1 D).mpr;dsimp [plusPart,minusPart];nlinarith [mul_pos P c0]
  have N : (1-K)/(K+1)<0 := div_neg_of_neg_of_pos (by linarith) K1
  have H' : (1-K)/(K+1)<min (warped 1 K c) 0 := lt_min H N
  have Z := min_le_right (warped 1 K c) 0
  have sq : (min (warped 1 K c) 0)^2<((1-K)/(K+1))^2 := by
    nlinarith [mul_pos (sub_pos.mpr H') (show 0< -min (warped 1 K c) 0 - (1-K)/(K+1) by linarith)]
  have E : 1-((1-K)/(K+1))^2=4*K/(K+1)^2 := by field_simp;ring
  have G : 4*K/(K+1)^2<worstSq 1 K c := by rw [←E,worstSq];linarith
  have F := positive_floor zero_lt_one hK.le c0.le c1
  apply (div_lt_div_iff₀ F (by positivity : 0<4*K)).mpr
  have G' := (div_lt_iff₀ (sq_pos_of_pos K1)).mp G
  simpa [mul_comm] using G'

end EndpointWorstDesign


