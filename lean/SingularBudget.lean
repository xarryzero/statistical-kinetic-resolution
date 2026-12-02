import SingularMetric
open Filter Topology Set
namespace SingularBudget
open SingularMetric
noncomputable section

def energy (e x z : ℝ) := (ss e*x^2-2*sv e*x*z+su e*z^2)/det e
def wedge : Set (ℝ×ℝ) := {v | 0≤v.1 ∧ -v.1≤2*v.2 ∧ 2*v.2≤v.1}
def costs (e : ℝ) := {t : ℝ | ∃ a z : ℝ, (a,z)∈wedge ∧ t=energy e (1+a) z}
def varFace (e : ℝ) := su e-4*sv e+4*ss e
def inflation (e : ℝ) := energy e 1 0 /sInf (costs e)

theorem wedge_is_positive_hull (a z : ℝ) : (a,z)∈wedge ↔
    ∃ p q : ℝ, 0≤p ∧ 0≤q ∧ a=p+q ∧ z=(-p+q)/2 := by
  constructor
  · rintro ⟨_,h₁,h₂⟩
    refine ⟨a/2-z,a/2+z,by linarith,by linarith,by ring,by ring⟩
  · rintro ⟨p,q,hp,hq,rfl,rfl⟩
    exact ⟨add_nonneg hp hq,by linarith,by linarith⟩

theorem positive {e : ℝ} (he : 0<e) : 0<ss e ∧ 0<det e ∧ 0<varFace e := by
  dsimp [ss,det,varFace,su,sv]; constructor
  · positivity
  constructor
  · positivity
  · linarith

theorem square_decomposition {e : ℝ} (he : 0<e) (x z : ℝ) :
    energy e x z= (ss e*x-sv e*z)^2/(ss e*det e)+z^2/ss e := by
  obtain ⟨hs,hd,_⟩:=positive he
  unfold energy; field_simp
  rw [← det_exact e]; ring

theorem local_opt {e : ℝ} (he : 0<e) (hsw : 1≤317*e) :
    IsLeast (costs e) (ss e/det e) := by
  obtain ⟨hs,hd,_⟩ := positive he
  constructor
  · refine ⟨0,0,by exact ⟨le_rfl,by norm_num,by norm_num⟩,?_⟩
    simp [energy]
  · rintro t ⟨a,z,⟨ha,hlo,hhi⟩,rfl⟩
    rw [square_decomposition he]
    have hp : 0≤ss e + sv e/2 := by dsimp [ss,sv]; linarith
    have hn : 0≤ss e - sv e/2 := by dsimp [ss,sv]; linarith
    have hx : ss e ≤ ss e*(1+a)-sv e*z := by
      obtain ⟨p,q,hp',hq',rfl,rfl⟩ := (wedge_is_positive_hull a z).mp ⟨ha,hlo,hhi⟩
      nlinarith only [mul_nonneg hp hp',mul_nonneg hn hq']
    have hsq := pow_le_pow_left₀ hs.le hx 2
    calc _ = (ss e)^2/(ss e*det e) := by field_simp; ring
         _ ≤ _ := le_trans (div_le_div_of_nonneg_right hsq (by positivity))
             (le_add_of_nonneg_right (by positivity))

theorem face_decomposition {e : ℝ} (he : 0<e) (x z : ℝ) :
    energy e x z=(x-2*z)^2/varFace e+
      ((2*ss e-sv e)*x+(su e-2*sv e)*z)^2/(varFace e*det e) := by
  obtain ⟨_,hd,hv⟩ := positive he
  unfold energy; field_simp; unfold varFace; rw [←det_exact e]; ring

theorem face_opt {e : ℝ} (he : 0<e) (hsw : 317*e≤1) :
    IsLeast (costs e) (1/varFace e) := by
  obtain ⟨_,hd,hv⟩ := positive he
  have hz : 0 ≤ sv e - 2*ss e := by unfold sv ss; linarith
  let z := (sv e-2*ss e)/varFace e
  have hn : 0≤z := div_nonneg hz hv.le
  constructor
  · refine ⟨2*z,z,⟨by positivity,by dsimp; linarith,by rfl⟩,?_⟩
    rw [face_decomposition he]
    have eq : (2*ss e-sv e)*(1+2*z)+(su e-2*sv e)*z=0 := by
      unfold z; field_simp; unfold varFace; ring
    simp [eq]
  · rintro t ⟨a,z,⟨_,_,h⟩,rfl⟩
    rw [face_decomposition he]
    have ha : 1≤1+a-2*z := by dsimp at h; linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) ha 2
    simp only [one_pow] at h2
    exact le_trans (div_le_div_of_nonneg_right h2 hv.le) (le_add_of_nonneg_right (by positivity))

theorem sharp_inflation {e : ℝ} (he : 0<e) :
    inflation e=1+(max 0 (1-317*e))^2/(16*e*(81+83*e)) := by
  obtain ⟨hs,hd,hv⟩ := positive he
  by_cases hsw : 1≤317*e
  · rw [inflation,(local_opt he hsw).csInf_eq,max_eq_left (by linarith)]
    unfold energy; simp [ne_of_gt hs,ne_of_gt hd]
  · rw [inflation,(face_opt he (le_of_not_ge hsw)).csInf_eq,max_eq_right (by linarith)]
    unfold energy; simp only [one_pow,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero,add_zero,mul_one]
    have hh : 81+83*e≠0 := by positivity
    field_simp; unfold varFace su ss sv det; ring

theorem scaled_budget_limit :
    Tendsto (fun e : ℝ => e*inflation e) (𝓝[>] 0) (𝓝 (1/1296:ℝ)) := by
  let F := fun e : ℝ => e+(max 0 (1-317*e))^2/(16*(81+83*e))
  have hf : ContinuousAt F 0 := by unfold F; fun_prop (disch := norm_num)
  have h0 : F 0=(1/1296:ℝ) := by norm_num [F]
  rw [←h0]
  apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0<e := he
  rw [sharp_inflation he']
  dsimp [F]
  have hh : 81+83*e≠0 := by positivity
  field_simp; ring

def free (e y z : ℝ) :=
    (-(1+7*e)/8*(ss e*y-sv e*z)+(25*e-1)/32*(su e*z-sv e*y))/det e

theorem exact_quotient {e : ℝ} (he : 0<e) (h1 : e≤1) (y z : ℝ) :
    IsLeast {t : ℝ | ∃ x : ℝ, t=cost e x y z} (energy e y z) := by
  obtain ⟨ha,hb⟩ := positive_eigenvalues he h1
  obtain ⟨_,hd,_⟩ := positive he
  have cert (x : ℝ) : cost e x y z=energy e y z+
      (1/(32*va e)+81/(32*vb e))*(x-free e y z)^2 := by
    unfold cost rawCost a b g energy free
    field_simp [ha.ne',hb.ne',hd.ne',he.ne']; unfold va vb ss sv su det; ring
  constructor
  · refine ⟨free e y z,?_⟩; rw [cert]; simp
  · rintro _ ⟨x,rfl⟩; rw [cert]; exact le_add_of_nonneg_right (by positivity)

end
end SingularBudget