import ClusterAtomic

/-! Arbitrary-order positive recovery for a prescribed (rather than emergent) atom.
The perturbation amplitude is inflated by a uniform O(H) so that the quadrature
atom actually exceeds the requested fraction, for every cluster configuration. -/
open Finset Polynomial ClusterGram ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterRecovery

theorem profile_slack (β θ M H D : ℝ) (hb : 0 ≤ β) (bt : β ≤ θ)
    (hm : 0 ≤ M) (hh : 0 ≤ H) (hD : 1+θ ≤ D)
    (eqn : θ-β=M*D^2*H) : M*H ≤ profile θ-profile β := by
  have ht := hb.trans bt
  have dp : 0<(1+θ)*(1+β) := by positivity
  have de : (1+θ)*(1+β) ≤ D^2 := by
    rw [sq]
    exact mul_le_mul hD (by linarith only [bt,hD]) (by positivity) (by linarith)
  have id : profile θ-profile β = (θ-β)/((1+θ)*(1+β)) := by
    unfold profile
    field_simp; ring
  rw [id,le_div_iff₀ dp,eqn]
  calc
    _ ≤ (M*H)*D^2 := mul_le_mul_of_nonneg_left de (mul_nonneg hm hh)
    _ = _ := by ring

/-- All centered raw moments through 2r are realized exactly on r+1 distinct
real nodes, including z with mass at least the imposed fraction. Bounds are
independent of lower weights and of the ratios of the distinct spacings. -/
theorem forcedMomentRecovery (r : ℕ) (hr : 0<r) (lo hi B : ℝ) (hlo : 0<lo)
    (hhi : lo≤hi) (hB : 0≤B) :
    ∃ R A H₀ : ℝ, 1≤R ∧ 0<A ∧ 0<H₀ ∧
    ∀ (x w : Fin r→ℝ) (z H β : ℝ) (u : Fin (2*r+1) →ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 →
    0<H → H≤H₀ → |z|≤H → (∀i,|x i|≤H) → lo≤β → β≤hi →
    u 0=0 → u (Fin.last (2*r))=1 → (∀j,|u j|≤B) →
    ∃ (v pw : Fin (r+1) →ℝ) (a : Fin (r+1)), Function.Injective v ∧ v a=z ∧
    (∀j,0<pw j) ∧ (∑j,pw j)=1 ∧ (∀j,|v j|≤R*H) ∧
    massScale x w z * profile β ≤ pw a ∧
    (∀j : Fin (2*r+1), ∑i, pw i * v i ^ j.val =
      (∑i,w i * x i ^ j.val) + gapScale x w z * (β+A*H) * u j) := by
  have hip := hlo.trans_le hhi
  obtain ⟨R,M,h,hR,hM,hp,make⟩ :=
    ClusterAtomic.uniformPolynomial r hr B (hi+1) lo (hi+1) hB (by linarith) hlo (by linarith)
  let A := M*(hi+2)^2
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨R,A,min h (1/A),hR,hA,lt_min hp (one_div_pos.mpr hA),?_⟩
  intro x w z H β u hx hz hw ws hH hs hzH hxH lb ub u0 ut hu
  have gs := harmonic_positive hr hx hz hw
  let θ := β+A*H
  let η := gapScale x w z*θ
  have bt : β≤θ := by dsimp [θ]; linarith [mul_nonneg hA.le hH.le]
  have bu : θ≤hi+1 := by
    have tiny := (le_div_iff₀ hA).mp (hs.trans (min_le_right _ _))
    dsimp [θ]; nlinarith only [tiny,ub]
  have gt : 0<θ := (hlo.trans_le lb).trans_le bt
  have er : η/gapScale x w z=θ := by dsimp [η]; field_simp
  obtain ⟨D⟩ := make x w z η H u hx hz hw ws hH (hs.trans (min_le_left _ _))
    hzH hxH u0 hu (mul_nonneg gs.le gt.le) (by rwa [er])
    (by rw [er,ut,mul_one]; exact lb.trans bt) (by rwa [er,ut,mul_one])
  have h1 : functional x w u η 1=1 := by
    simpa [ws,u0] using rawMoments x w u η (0 : Fin (2*r+1))
  obtain ⟨v,pw,a,vi,va,wp,wp1,wpa,roots,mom⟩ := ClusterRealNodes.anchoredRecovery
    hr D.rep.monic D.rep.degreeQ (functional x w u η) h1 D.rep.positive z D.rep.factor D.rep.reproduce
  refine ⟨v,pw,a,vi,va,wp,wp1,?_,?_,?_⟩
  · intro j
    by_cases je : j=a
    · rw [je,va]
      exact hzH.trans (by nlinarith only [mul_le_mul_of_nonneg_right hR hH.le])
    · exact D.root_radius _ (roots j je)
  · rw [wpa]
    have near := D.near
    rw [er,ut,mul_one] at near
    have op := Real.sqrt_pos.mp (evalBasis hr x w z hx hz hw).1
    have slack := profile_slack β θ M H (hi+2) (hlo.le.trans lb) bt hM.le hH.le
      (by linarith only [bu]) (by dsimp [θ,A]; ring)
    have e := (abs_le.mp near).1
    nlinarith only [e,mul_le_mul_of_nonneg_left slack op.le]
  · intro j
    have q := mom (X^j.val) (by rw [natDegree_X_pow]; omega)
    rw [rawMoments] at q
    simpa only [eval_pow,eval_X,mul_comm (pw _) _] using q.symm

end ClusterRecovery