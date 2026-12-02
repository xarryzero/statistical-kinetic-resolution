import ClusterMoving
import ClusterExactNodes

/-! Quantitative global lower certificates on a physical half-line for genuine
Laplace measurements. Local double contacts control sign in a fixed neighborhood;
a small amount of the shifted escape witness controls the unbounded complement. -/
open Set Finset Polynomial ClusterCardinal ClusterJets
open scoped BigOperators
noncomputable section
namespace ClusterBarrier

def growth {m : ℕ} (s : Fin m→ℝ) (j : ℕ) (l : ℝ) :=
  ∑i, |s i^j| * Real.exp (s i*l)

theorem halfLineBound {m : ℕ} (s b : Fin m→ℝ) (j : ℕ) (l x : ℝ) (sn : ∀i,s i≤0)
    (lx : l≤x) : |expJet s b j x| ≤ growth s j l * ‖b‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  unfold growth
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  have hi : |b i|≤‖b‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b i
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lx (sn i))
  calc
    _ ≤ (|s i^j| * ‖b‖)*Real.exp (s i*l) := mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem growth_nonneg {m : ℕ} (s : Fin m→ℝ) (j : ℕ) (l : ℝ) : 0≤growth s j l :=
  sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

def drift {m : ℕ} (a c : Fin m→ℝ) (j : ℕ) := ∑i, |a i^j*c i| * (2*|a i|)

theorem driftBound {m : ℕ} (a c : Fin m→ℝ) (j : ℕ) (x : ℝ) (sm : ∀i,|a i| * |x|≤1) :
    |expJet a c j x-expJet a c j 0| ≤ drift a c j * |x| := by
  simp only [expJet,drift,mul_zero,Real.exp_zero,mul_one,←sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hh := Real.abs_exp_sub_one_le (show |a i*x|≤1 by rw [abs_mul]; exact sm i)
  rw [abs_mul] at hh
  rw [show a i^j*c i*Real.exp (a i*x)-a i^j*c i=a i^j*c i*(Real.exp (a i*x)-1) by ring,abs_mul]
  calc
    _ ≤ |a i^j*c i| * (2*(|a i| * |x|)) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by ring

def top {n r : ℕ} (a c : Fin n→ℝ) := expJet a c (2*r) 0/(2*r).factorial

/-- Uniform contact estimate on any near-center interval of radius p containing
the r moving contacts. In particular p can be a fixed radius for sign, or
the cluster radius for a sharp relative error. -/
theorem movingNear {n r : ℕ} (hr : 0<r) (a c : Fin n→ℝ) (s : Fin (2*r+1)→ℝ)
    (sn : ∀j,s j≤0) (K : ℝ) (kp : 0≤K) :
    ∃ E h : ℝ, 0<E ∧ 0<h ∧ ∀ (H p : ℝ), 0<H → H≤p → p≤h →
    ∀ (V : Finset ℝ), V.card=r → (∀y∈V,|y|≤H) → ∀ b : Fin (2*r+1)→ℝ, ‖b‖≤K*H →
    (∀y∈V, expJet a c 0 y+expJet s b 0 y=0) →
    (∀y∈V, expJet a c 1 y+expJet s b 1 y=0) → ∀x, |x|≤p →
    |(expJet a c 0 x+expJet s b 0 x)-((Lagrange.nodal V id).eval x)^2*top (r:=r) a c| ≤
      ((Lagrange.nodal V id).eval x)^2 * E * p := by
  let A := 1+∑i,|a i|
  have ap : 0<A := by dsimp [A]; positivity
  let E := 1+drift a c (2*r)+growth s (2*r) (-1)*K
  have dn : 0≤drift a c (2*r) := sum_nonneg (fun _ _ => by positivity)
  have gn := growth_nonneg s (2*r) (-1)
  have ep : 0<E := by dsimp [E]; positivity
  refine ⟨E,min 1 (1/A),ep,lt_min zero_lt_one (one_div_pos.mpr ap),?_⟩
  intro H p Hp Hle psm V vc hv b bn z0 z1 x xp
  have pp := Hp.trans_le Hle
  have sm1 : p≤1 := psm.trans (min_le_left _ _)
  have sml := (le_div_iff₀ ap).mp (psm.trans (min_le_right _ _))
  let f (m : ℕ) (u : ℝ) := expJet a c m u + expJet s b m u
  have fd (m : ℕ) (_ : m<2*r) (y : ℝ) : HasDerivAt (f m) (f (m+1) y) y :=
    (expJet_hasDerivAt a c m y).add (expJet_hasDerivAt s b m y)
  by_cases xm : x∈V
  · have q0 : (Lagrange.nodal V id).eval x=0 := Lagrange.eval_nodal_at_node (v:=id) xm
    simp [q0,z0 x xm]
  · obtain ⟨ξ,hξ,eq⟩ := hermite_remainder hr f fd V vc xm
      (fun y hy => abs_le.mp ((hv y hy).trans Hle)) (abs_le.mp xp) 0 (by simp; omega)
      (by intro y hy; simpa [f] using z0 y hy) (by intro y hy; simpa [f] using z1 y hy)
    have xx : |ξ|≤p := abs_le.mpr hξ
    have dB := driftBound a c (2*r) ξ (fun i => by
      have ai := single_le_sum (s:=univ) (fun j _ => abs_nonneg (a j)) (mem_univ i)
      have ail : |a i|≤A := by dsimp [A]; linarith
      calc
        _ ≤ A*p := mul_le_mul ail xx (abs_nonneg _) ap.le
        _ ≤ 1 := by linarith only [sml])
    have sB := halfLineBound s b (2*r) (-1) ξ sn (by linarith [hξ.1])
    have topB : |(f (2*r) ξ-expJet a c (2*r) 0)| ≤ E*p := by
      change |expJet a c (2*r) ξ+expJet s b (2*r) ξ-expJet a c (2*r) 0|≤_
      rw [add_sub_right_comm]
      apply (abs_add_le _ _).trans
      have e1 := dB.trans (mul_le_mul_of_nonneg_left xx dn)
      have e2 := sB.trans (mul_le_mul_of_nonneg_left (bn.trans (mul_le_mul_of_nonneg_left Hle kp)) gn)
      apply (add_le_add e1 e2).trans
      dsimp [E]; nlinarith only [pp]
    simp only [eval_zero,sub_zero] at eq
    change f 0 x = ((Lagrange.nodal V id).eval x)^2*f (2*r) ξ/(2*r).factorial at eq
    change |f 0 x-_|≤_
    rw [eq]
    let Q2 := ((Lagrange.nodal V id).eval x)^2
    have hQ : 0≤Q2 := sq_nonneg _
    change |Q2*_ / _ -Q2*top (r:=r) a c|≤Q2*E*p
    rw [show Q2*f (2*r) ξ/(2*r).factorial-Q2*top (r:=r) a c =
       Q2*((f (2*r) ξ-expJet a c (2*r) 0)/(2*r).factorial) by dsimp [top]; ring,
        abs_mul,abs_of_nonneg hQ,abs_div,
        abs_of_pos (show 0<((2*r).factorial:ℝ) by positivity),mul_assoc]
    have ff : 1≤((2*r).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*r)
    exact mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) ff).trans topB) hQ

end ClusterBarrier