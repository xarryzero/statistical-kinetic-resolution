import EndpointContacts
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
open Set Matrix ExponentialConfluence EndpointContacts
noncomputable section
namespace EndpointOrientation

theorem sign_on_chord (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ s∈Icc (0:ℝ) 1, f s ≠ 0) : 0 < f 0 * f 1 := by
  have h0 := hn 0 ⟨by norm_num, by norm_num⟩
  have h1 := hn 1 ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne h0 with h0|h0 <;> rcases lt_or_gt_of_ne h1 with h1|h1
  · exact mul_pos_of_neg_of_neg h0 h1
  · obtain ⟨s,hs,h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc ⟨h0.le,h1.le⟩
    exact (hn s hs h).elim
  · obtain ⟨s,hs,h⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hc ⟨h1.le,h0.le⟩
    exact (hn s hs h).elim
  · exact mul_pos h0 h1

def chord {n : ℕ} (z w : Fin n → ℝ) (s : ℝ) (i : Fin n) := (1-s)*z i+s*w i

@[simp] theorem chord_zero {n : ℕ} (z w : Fin n → ℝ) : chord z w 0=z := by funext i; simp [chord]
@[simp] theorem chord_one {n : ℕ} (z w : Fin n → ℝ) : chord z w 1=w := by funext i; simp [chord]

theorem chord_mono {n : ℕ} {z w : Fin n → ℝ} (hz : Monotone z) (hw : Monotone w)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : Monotone (chord z w s) := by
  intro i j hij
  exact add_le_add (mul_le_mul_of_nonneg_left (hz hij) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (hw hij) hs.1)

theorem chord_pattern {n : ℕ} {z w : Fin n → ℝ} (hz : Monotone z) (hw : Monotone w)
    (h : ∀ i j, z i=z j ↔ w i=w j) {s : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (i j : Fin n) : z i=z j ↔ chord z w s i=chord z w s j := by
  constructor
  · intro hij; simp [chord,hij,(h i j).mp hij]
  · intro hc
    symm
    wlog hl : i≤j generalizing i j
    · exact (this j i hc.symm (le_of_not_ge hl)).symm
    by_contra hn
    have hzi : z i < z j := lt_of_le_of_ne (hz hl) (Ne.symm hn)
    have hwi : w i < w j := lt_of_le_of_ne (hw hl) (fun he => hn ((h i j).mpr he).symm)
    unfold chord at hc
    by_cases h0 : s=0
    · exact hn (by simpa [h0] using hc.symm)
    · exact (ne_of_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hzi.le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left hwi (lt_of_le_of_ne hs.1 (Ne.symm h0))))) hc

theorem order_pattern {n : ℕ} {z w : Fin n → ℝ} (h : ∀ i j, z i=z j ↔ w i=w j) (j : Fin n) :
    localOrder z j = localOrder w j := by
  classical
  have e : Finset.univ.filter (fun i => z i=z j) = Finset.univ.filter (fun i => w i=w j) := by
    ext i; simp [h]
  unfold localOrder firstEqual
  simp only [e]

def fixedPattern {n : ℕ} (t z w : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (t j)^(localOrder z i)*Real.exp (t j*chord z w s i)
end EndpointOrientation
namespace EndpointOrientation
open Set Matrix ExponentialConfluence EndpointContacts
theorem fixed_confluence_orientation {n : ℕ} {t z w : Fin n → ℝ} (ht : StrictMono t)
    (hz : Monotone z) (hw : Monotone w) (hs : ∀ i j, z i=z j ↔ w i=w j) :
    0 < (collocation t z).det*(collocation t w).det := by
  let f (s : ℝ) := (fixedPattern t z w s).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    unfold fixedPattern chord
    fun_prop
  have he (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) : fixedPattern t z w s = collocation t (chord z w s) := by
    ext i j; unfold fixedPattern collocation
    rw [order_pattern (chord_pattern hz hw hs hs') i]
  have hn (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) : f s ≠ 0 := by
    change (fixedPattern t z w s).det ≠ 0; rw [he s hs']
    exact collocation_det_ne_zero ht (chord_mono hz hw hs')
  have fz := he 0 ⟨le_rfl, by norm_num⟩
  have fw := he 1 ⟨by norm_num,le_rfl⟩
  have hh := sign_on_chord f hc.continuousOn hn
  simpa [f,fz,fw] using hh

/-- Changes of sampling times preserve the sign at each fixed configuration,
even when the query configuration has arbitrarily many confluent sites. -/
theorem frequency_orientation {n : ℕ} {t v z : Fin n → ℝ} (ht : StrictMono t)
    (hv : StrictMono v) (hz : Monotone z) :
    0 < (collocation t z).det*(collocation v z).det := by
  let f (s : ℝ) := (collocation (chord t v s) z).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i; apply continuous_pi; intro j
    unfold chord collocation; fun_prop
  have hii (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : StrictMono (chord t v s) := by
    intro i j e
    by_cases h0 : s=0
    · simpa [h0,chord] using ht e
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ht e).le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left (hv e) (lt_of_le_of_ne hs.1 (Ne.symm h0)))
  have hh := sign_on_chord f hc.continuousOn (fun s hs => collocation_det_ne_zero (hii s hs) hz)
  simpa [f] using hh
end EndpointOrientation

