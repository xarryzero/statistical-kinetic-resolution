import ConeBudget
open scoped InnerProductSpace
noncomputable section
namespace EndpointAperture

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def unit (x : E) : E := (‖x‖⁻¹ : ℝ) • x
def pair (U : I → E) (a b : I) : ℝ := ⟪unit (U a),unit (U b)⟫_ℝ
def gram (U : I → E) (a b : I) : ℝ := ⟪U a,U b⟫_ℝ

theorem unit_norm {x : E} (h : x ≠ 0) : ‖unit x‖=1 := by
  simp [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),norm_ne_zero_iff.mpr h]

theorem pair_formula (U : I → E) (a b : I) :
    pair U a b = gram U a b / (‖U a‖*‖U b‖) := by
  simp [pair, gram, unit,real_inner_smul_left,real_inner_smul_right, div_eq_mul_inv]; ring

theorem pair_comm (U : I → E) (a b : I) : pair U a b=pair U b a := real_inner_comm _ _

theorem pair_le_one (U : I → E) (hn : ∀ i, U i ≠ 0) (a b : I) : pair U a b ≤ 1 := by
  simpa [pair,unit_norm (hn a),unit_norm (hn b)] using real_inner_le_norm (unit (U a)) (unit (U b))

variable [LinearOrder I]

theorem normalized_triple (U : I → E) (hn : ∀ i, U i ≠ 0)
    (h2 : ∀ a b c : I, a<b → b<c →
      gram U a c * gram U b b < gram U a b * gram U b c)
    {a b c : I} (hab : a < b) (hbc : b < c) :
    pair U a c < pair U a b * pair U b c := by
  have h := h2 a b c hab hbc
  have hb : gram U b b = ‖U b‖*‖U b‖ := by rw [gram,real_inner_self_eq_norm_sq,pow_two]
  rw [hb] at h
  rw [pair_formula,pair_formula,pair_formula,div_mul_div_comm]
  apply (div_lt_div_iff₀ (mul_pos (norm_pos_iff.mpr (hn a)) (norm_pos_iff.mpr (hn c)))
    (mul_pos (mul_pos (norm_pos_iff.mpr (hn a)) (norm_pos_iff.mpr (hn b)))
      (mul_pos (norm_pos_iff.mpr (hn b)) (norm_pos_iff.mpr (hn c))))).2
  convert mul_lt_mul_of_pos_right h (mul_pos (norm_pos_iff.mpr (hn a)) (norm_pos_iff.mpr (hn c))) using 1; ring

theorem outward (U : I → E) (hn : ∀ i, U i ≠ 0)
    (hp : ∀ a b, 0 < gram U a b)
    (h2 : ∀ a b c : I, a<b → b<c →
      gram U a c * gram U b b < gram U a b * gram U b c)
    {a b c : I} (hab : a < b) (hbc : b < c) :
    pair U a c < pair U a b ∧ pair U a c < pair U b c := by
  have pos (i j : I) : 0 < pair U i j := by
    rw [pair_formula];exact div_pos (hp i j) (mul_pos (norm_pos_iff.mpr (hn _)) (norm_pos_iff.mpr (hn _)))
  have h := normalized_triple U hn h2 hab hbc
  exact ⟨h.trans_le (mul_le_of_le_one_right (pos a b).le (pair_le_one U hn b c)),
    h.trans_le (mul_le_of_le_one_left (pos b c).le (pair_le_one U hn a b))⟩

theorem endpoint_minimum (U : I → E) (hn : ∀ i, U i ≠ 0)
    (hp : ∀ a b, 0 < gram U a b)
    (h2 : ∀ a b c : I, a<b → b<c →
      gram U a c * gram U b b < gram U a b * gram U b c)
    (l o u : I) (hl : ∀ i, l ≤ i) (hu : ∀ i, i ≤ u) (x : I) :
    min (pair U o l) (pair U o u) ≤ pair U o x := by
  rcases lt_trichotomy x o with h|rfl|h
  · apply (min_le_left _ _).trans
    rw [pair_comm U o l,pair_comm U o x]
    rcases (hl x).lt_or_eq with hx|rfl
    · exact (outward U hn hp h2 hx h).2.le
    · exact le_rfl
  · have ho : pair U x x = 1 := by simp [pair,real_inner_self_eq_norm_sq,unit_norm (hn x)]
    rw [ho];exact (min_le_left _ _).trans (pair_le_one U hn x l)
  · apply (min_le_right _ _).trans
    rcases (hu x).lt_or_eq with hx|rfl
    · exact (outward U hn hp h2 h hx).1.le
    · exact le_rfl

/-- Exact optimization over all bounded metrics and positive conic combinations.
The remaining physical input is the signed Gram minor property of the projected
exponential channel curve, stated here on its entire ordered rate domain. -/
theorem sharp_budget (U : I → E) (hn : ∀ i, U i ≠ 0)
    (hp : ∀ a b, 0 < gram U a b)
    (h2 : ∀ a b c : I, a<b → b<c →
      gram U a c * gram U b b < gram U a b * gram U b c)
    (l o u : I) (hl : ∀ i, l ≤ i) (hu : ∀ i, i ≤ u)
    {m M : ℝ} (hm : 0<m) (hM : m≤M) :
    let S := Set.range (fun i => unit (U i))
    let c := min (pair U o l) (pair U o u)
    IsLeast (ConeBudget.possible m M (unit (U o)) {w | w ∈ closure {x | ConeBudget.PositiveSpan S x} ∧ ‖w‖=1})
      (BudgetDistortion.worstSq m M c) := by
  dsimp only
  refine ConeBudget.sharp_closed_cone hm hM ?_ _ (unit_norm (hn o)) _ ?_ ?_
  · apply le_min <;> rw [pair_formula] <;> exact div_nonneg (hp _ _).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rintro w ⟨i,rfl⟩
    simpa [unit_norm (hn i)] using endpoint_minimum U hn hp h2 l o u hl hu i
  · by_cases h : pair U o l ≤ pair U o u
    · exact ⟨unit (U l),⟨l,rfl⟩,unit_norm (hn _), (min_eq_left h).symm⟩
    · exact ⟨unit (U u),⟨u,rfl⟩,unit_norm (hn _), (min_eq_right (le_of_not_ge h)).symm⟩

end EndpointAperture
