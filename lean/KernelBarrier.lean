import KernelMoving
open Set Finset Polynomial KernelMoving
open scoped BigOperators
noncomputable section
namespace KernelBarrier

def moved {n} (f : Fin n→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (b : Fin n→ℝ) (m : ℕ) (x : ℝ) :=
  g m x+sumF f b m x

def top (M : ℕ) (g : ℕ→ℝ→ℝ) := g M 0/M.factorial

theorem raw_bound {n} (f : Fin n→ℕ→ℝ→ℝ) (b : Fin n→ℝ) (m : ℕ) (x B : ℝ)
    (h : ∀j, |f j m x|≤B) : |sumF f b m x| ≤ n*B*‖b‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin n, B*‖b‖ := by
      apply sum_le_sum; intro j _
      rw [abs_mul,mul_comm (|b j|)]
      exact mul_le_mul (h j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b j)
        (abs_nonneg _) ((abs_nonneg _).trans (h j))
    _ = _ := by simp; ring

theorem moved_chain {n M} (f : Fin n→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (b : Fin n→ℝ) (R : ℝ)
    (df : ∀j,chain M (f j) R) (dg : chain M g R) : chain M (moved f g b) R := by
  intro j hj x hx; apply (dg j hj x hx).add
  apply HasDerivAt.sum; intro i _
  exact (df i j hj x hx).const_mul _

/-- The value of a moving potential divided by the squared nodal polynomial is
an average-order top jet evaluated somewhere in the same actual parameter interval. -/
theorem near_point {r n} (hr : 0<r) (f : Fin n→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (b : Fin n→ℝ)
    (p R : ℝ) (hp : 0≤p) (leR : p≤R) (df : ∀j,chain (2*r) (f j) R) (dg : chain (2*r) g R)
    (V : Finset ℝ) (vc : V.card=r) (vsmall : ∀y∈V,|y|≤p)
    (v0 : ∀y∈V,moved f g b 0 y=0) (v1 : ∀y∈V,moved f g b 1 y=0)
    (x : ℝ) (hx : |x|≤p) : ∃ y : ℝ, |y|≤p ∧
      moved f g b 0 x=((Lagrange.nodal V id).eval x)^2*(moved f g b (2*r) y/(2*r).factorial) := by
  classical
  by_cases hi : x∈V
  · have q0 : (Lagrange.nodal V id).eval x=0 := Lagrange.eval_nodal_at_node (v:=id) hi
    exact ⟨0,by simpa using hp,by simp [v0 x hi,q0]⟩
  · have sub : Icc (-p) p⊆Icc (-R) R := Icc_subset_Icc (neg_le_neg leR) leR
    obtain ⟨y,hy,eqn⟩:=ClusterLocalHermite.hermite_remainder hr (moved f g b)
      (fun j hj u hu=>moved_chain f g b R df dg j hj u (sub hu)) V vc hi
      (fun y hy=>abs_le.mp (vsmall y hy)) (abs_le.mp hx) 0 (by simp; omega)
      (by intro y hy; simpa using v0 y hy) (by intro y hy; simpa using v1 y hy)
    exact ⟨y,abs_le.mpr hy,by simpa only [eval_zero,sub_zero,mul_div_assoc] using eqn⟩

theorem near_error {r n} (hr : 0<r) (f : Fin n→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (b : Fin n→ℝ)
    (p R B ω : ℝ) (hp : 0≤p) (leR : p≤R) (df : ∀j,chain (2*r) (f j) R) (dg : chain (2*r) g R)
    (fb : ∀j y,|y|≤p → |f j (2*r) y|≤B) (modg : ∀y,|y|≤p → |g (2*r) y-g (2*r) 0|≤ω)
    (V : Finset ℝ) (vc : V.card=r) (vsmall : ∀y∈V,|y|≤p)
    (v0 : ∀y∈V,moved f g b 0 y=0) (v1 : ∀y∈V,moved f g b 1 y=0)
    (x : ℝ) (hx : |x|≤p) :
    |moved f g b 0 x-((Lagrange.nodal V id).eval x)^2*top (2*r) g| ≤
      ((Lagrange.nodal V id).eval x)^2*(ω+n*B*‖b‖) := by
  obtain ⟨y,hy,eqn⟩:=near_point hr f g b p R hp leR df dg V vc vsmall v0 v1 x hx
  rw [eqn,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [moved,top,←sub_div,add_sub_right_comm,abs_div,abs_of_pos (by positivity : 0<((2*r).factorial:ℝ))]
  apply le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos (2*r)))
  exact (abs_add_le _ _).trans ((add_le_add (modg y hy) (raw_bound f b (2*r) y B (fun j=>fb j y hy))))

end KernelBarrier