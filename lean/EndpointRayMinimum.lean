import EndpointFace
import EndpointSlice
open scoped BigOperators Topology InnerProductSpace
open Set EndpointCone
noncomputable section
namespace EndpointRayMinimum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def gain (v w : E) := (max (-⟪v,w⟫_ℝ) 0)^2 / ‖w‖^2
def amplitude (v w : E) := max (-⟪v,w⟫_ℝ) 0 / ‖w‖^2

theorem norm_sq_ray (v w : E) (a : ℝ) : ‖v+a • w‖^2=‖v‖^2+2*a*⟪v,w⟫_ℝ+a^2*‖w‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]; ring

theorem optimum (v w : E) (hw : w≠0) :
    IsLeast ((fun a : ℝ => ‖v+a • w‖^2) '' Ici 0) (‖v‖^2-gain v w) := by
  let d := ⟪v,w⟫_ℝ
  let s := ‖w‖^2
  have hs : 0<s := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have ho : 0≤amplitude v w := div_nonneg (le_max_right _ _) hs.le
  have he : ‖v+amplitude v w • w‖^2=‖v‖^2-gain v w := by
    rw [norm_sq_ray]; change ‖v‖^2+2*(max (-d) 0/s)*d+(max (-d) 0/s)^2*s=‖v‖^2-(max (-d) 0)^2/s
    by_cases hd : d≤0
    · rw [max_eq_left (by linarith)]; field_simp; ring
    · rw [max_eq_right (by linarith)]; simp
  refine ⟨⟨_,ho,he⟩,?_⟩; rintro _ ⟨a,ha,rfl⟩
  change ‖v‖^2-gain v w≤‖v+a • w‖^2
  rw [norm_sq_ray]; change ‖v‖^2-(max (-d) 0)^2/s ≤ ‖v‖^2+2*a*d+a^2*s
  by_cases hd : d≤0
  · rw [max_eq_left (by linarith)]; have square := sq_nonneg (a*s+d)
    apply (mul_le_mul_iff_of_pos_right hs).mp
    rw [sub_mul,div_mul_cancel₀ _ hs.ne']; nlinarith only [square]
  · rw [max_eq_right (by linarith)]; change 0≤a at ha
    have e := mul_nonneg ha (le_of_not_ge hd)
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero]
    nlinarith only [e,mul_nonneg (sq_nonneg a) hs.le]

theorem exposed_ray [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S)
    (w : E) (f b : E →L[ℝ] ℝ) (δ : ℝ) (hδ : 0<δ)
    (hf : ∀ x∈S,δ≤f x) (hb : ∀ x∈S,0≤b x) {x : E}
    (hx : x∈closedSpan S) (hz : b x=0) (he : ∀ p∈S,b p=0 → p=w) :
    ∃ a : ℝ, 0≤a ∧ x=a • w := by
  classical
  obtain ⟨n,a,p,ha,hp,hx'⟩ := EndpointSlice.exposed_representation hS f b δ hδ hf hb hx hz
  refine ⟨∑ j,if p j=0 then 0 else a j,Finset.sum_nonneg (fun j _ => by split <;> simp [ha]),?_⟩
  rw [←hx',Finset.sum_smul]; apply Finset.sum_congr rfl
  intro i _
  rcases hp i with z|⟨h1,h2⟩
  · simp [z]
  · by_cases hh : p i=0
    · simp [hh]
    · rw [if_neg hh,he _ h1 h2]

theorem two_endpoint [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S)
    (v u w : E) (hu : u∈S) (hw : w∈S) (hu0 : u≠0) (hw0 : w≠0)
    (f b : E →L[ℝ] ℝ) (δ : ℝ) (hδ : 0<δ) (hf : ∀ z∈S,δ≤f z)
    (hb : ∀ z∈S,0≤b z) {x : E} (hx : x∈closedSpan S) (hz : b x=0)
    (hmin : ∀ z∈closedSpan S,‖v+x‖^2≤‖v+z‖^2)
    (face : (∀ p∈S,b p=0 → p=u) ∨ (∀ p∈S,b p=0 → p=w)) :
    ‖v+x‖^2=‖v‖^2-max (gain v u) (gain v w) := by
  have upper (q : E) (h : q∈S) (hn : q≠0) : ‖v+x‖^2≤‖v‖^2-gain v q := by
    obtain ⟨a,ha,he⟩ := (optimum v q hn).1
    exact (hmin _ (closed_scale ha (subset_closure (ConeBudget.PositiveSpan.gen h)))).trans_eq he
  have lower (q : E) (hn : q≠0) (h : ∀ p∈S,b p=0 → p=q) : ‖v‖^2-gain v q≤‖v+x‖^2 := by
    obtain ⟨a,ha,rfl⟩ := exposed_ray hS q f b δ hδ hf hb hx hz h
    exact (optimum v q hn).2 ⟨a,ha,rfl⟩
  apply le_antisymm
  · rcases le_total (gain v u) (gain v w) with e|e
    · simpa [max_eq_right e] using upper w hw hw0
    · simpa [max_eq_left e] using upper u hu hu0
  · rcases face with h|h
    · exact (sub_le_sub_left (le_max_left _ _) _).trans (lower u hu0 h)
    · exact (sub_le_sub_left (le_max_right _ _) _).trans (lower w hw0 h)
end EndpointRayMinimum