import SingularRates

/- Algebraic links between the restricted-inverse proof and the physical
   witness already validated by SingularRecovery and SingularRates. -/
namespace RoundFiveAlignment
open SingularMetric SingularRecovery

/-- The exact annihilation holds for the actual upper witness at every
    displacement at which its mass formula is defined. -/
theorem witness_in_plane {l h : ℝ} (hd : H (h * V l h) + 1 / 4 ≠ 0) :
    g (X l h) (X l h + Y l h)
      (3 * X l h / 4 + 3 * Y l h / 2 + Z l h) = 0 := by
  have hc := cancellation hd
  unfold g
  linarith only [hc]

/-- Raw-coordinate leading moments of the same physical witness. -/
theorem limiting_raw {l : ℝ} (hl : l < 1) :
    X l 0 = -B l ∧ X l 0 + Y l 0 = B l ∧
    3 * X l 0 / 4 + 3 * Y l 0 / 2 + Z l 0 = 11 * B l / 4 := by
  obtain ⟨_, hx, hy, hz⟩ := masses_zero hl
  rw [hx, hy, hz]
  constructor
  · rfl
  constructor <;> ring

/-- The covariance pairings of b₂−2b₃ = (−5/2,4,−2) with the
    coordinate functionals give the limiting raw vector divided by 16.
    The last identity supplies the squared dual norm. -/
theorem limiting_dual_alignment :
    (16:ℝ) * (-5/2 + (7/8)*4 + (17/32)*(-2)) = -1 ∧
    (16:ℝ) * ((7/8)*(-5/2) + 4 + (7/8)*(-2)) = 1 ∧
    (16:ℝ) * ((17/32)*(-5/2) + (7/8)*4 - 2) = 11/4 ∧
    covariance 0 (-5/2) 4 (-2) = 1/16 := by
  norm_num [covariance]

end RoundFiveAlignment
