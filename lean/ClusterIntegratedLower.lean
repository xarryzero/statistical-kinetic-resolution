import ClusterGlobalLower
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration of the global measured support witness over every admissible
physical probability law, with a uniform O(beta*d²*H) error. -/
open Finset Polynomial Set MeasureTheory ClusterJets ClusterBarrier ClusterGlobalLower
open ClusterCardinal ClusterCertificate
open scoped BigOperators
noncomputable section
namespace ClusterIntegratedLower

theorem atomIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ] (ψ : ℝ→ℝ)
    (hi : Integrable ψ μ) {z m : ℝ} (zn : 0≤ψ z) (ha : m≤μ.real {z})
    (pos : ∀ᵐ x ∂μ,0≤ψ x) : m*ψ z ≤ ∫x,ψ x ∂μ := by
  have h := integral_mono_ae ((integrable_const (μ:=μ) (ψ z)).indicator (measurableSet_singleton z)) hi
    (show ∀ᵐ x ∂μ, ({z}:Set ℝ).indicator (fun _ => ψ z) x ≤ ψ x by
      filter_upwards [pos] with x hx
      by_cases iz : x=z
      · simp [iz]
      · simp [Set.indicator,iz,hx])
  rw [integral_indicator_const _ (measurableSet_singleton z),smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_right ha zn).trans h

theorem integrateSharp {r : ℕ} (hr : 0<r) (x w : Fin r→ℝ) (z β γ E : ℝ)
    (hb : 0≤β) (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ψ : ℝ→ℝ) (hi : Integrable ψ μ)
    (ha : massScale x w z*profile β≤μ.real {z}) (zn : 0≤ψ z) (pos : ∀ᵐ y ∂μ,0≤ψ y)
    (pz : |ψ z-((kernel x w z β).eval z)^2*γ| ≤ ((kernel x w z β).eval z)^2*E)
    (px : ∀i, |ψ (x i)-((kernel x w z β).eval (x i))^2*γ| ≤ ((kernel x w z β).eval (x i))^2*E) :
    (gapScale x w z*β)*(γ-(1+2*β)*E) ≤ (∫y,ψ y ∂μ)-∑i,w i*ψ (x i) := by
  let m := massScale x w z*profile β
  let Z := ((kernel x w z β).eval z)^2
  let N (i) := ((kernel x w z β).eval (x i))^2
  let D := gapScale x w z
  have mp : 0≤m := mul_nonneg (Real.sqrt_pos.mp (ClusterGram.evalBasis hr x w z hx hz hw).1).le
    (div_nonneg hb (by positivity))
  have atom := atomIntegral ψ hi zn ha pos
  change m*ψ z≤_ at atom
  have lower : m*Z*(γ-E) ≤ ∫y,ψ y ∂μ := by
    apply le_trans _ atom
    have ge := (abs_le.mp pz).1
    change -(Z*E) ≤ ψ z-Z*γ at ge
    nlinarith only [mul_le_mul_of_nonneg_left ge mp]
  have upper : (∑i,w i*ψ (x i)) ≤ (∑i,w i*N i)*(γ+E) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have ge := (abs_le.mp (px i)).2
    change ψ (x i)-N i*γ≤N i*E at ge
    nlinarith only [mul_le_mul_of_nonneg_left ge (hw i).le]
  have energ : (∑i,w i*N i)=β^2*D := kernelEnergy hr x w z β hx hz hw
  have id : m*Z-(∑i,w i*N i)=β*D := exactWitnessGap hr x w z β hb hx hz hw
  have mz : m*Z=β*D+β^2*D := by linarith only [id,energ]
  rw [mz] at lower
  rw [energ] at upper
  change D*β*(γ-(1+2*β)*E)≤_
  linarith only [lower,upper]

theorem expIntegrable {n : ℕ} (a c : Fin n→ℝ) (an : ∀i,a i≤0) (l : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : ∀ᵐ x ∂μ,l≤x) :
    Integrable (expJet a c 0) μ := by
  have cont : Continuous (expJet a c 0) := continuous_iff_continuousAt.mpr
    (fun x => (expJet_hasDerivAt a c 0 x).continuousAt)
  apply Integrable.mono' (integrable_const (growth a 0 l*‖c‖)) cont.aestronglyMeasurable
  filter_upwards [supp] with x hx
  simpa only [Real.norm_eq_abs] using halfLineBound a c 0 l x an hx

/-- Lower action for every probability law on the finite rate half-line.
Assumptions give two *static*, measured support functions, independent of the
moving cluster. Corrections to their channel coefficients are O(H). -/
theorem uniformIntegratedBarrier {n r : ℕ} (hr : 0<r) (a c e : Fin n→ℝ) (an : ∀i,a i≤0)
    (s : Fin (2*r+1)→ℝ) (si : Function.Injective s) (sn : ∀j,s j≤0)
    (l hi : ℝ) (hip : 0<hi) (cj : ∀m<2*r,expJet a c m 0=0) (ej : ∀m<2*r,expJet a e m 0=0)
    (tc : 0<top (r:=r) a c) (te : 0<top (r:=r) a e)
    (global : ∀x,l≤x → 0≤expJet a c 0 x)
    (margin : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀x,l≤x → ρ≤|x| → m≤expJet a e 0 x) :
    ∃ W K h : ℝ,0<W ∧ 0<K ∧ 0<h ∧ ∀ (x w : Fin r→ℝ) (z H β : ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    |z|≤H → l≤z → 0<H → H≤h → 0<β → β≤hi →
    ∃ b d : Fin (2*r+1)→ℝ, ‖b‖≤K*H ∧ ‖d‖≤K*H ∧
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ,l≤y) →
    massScale x w z*profile β≤μ.real {z} →
    let ψ := fun y => curve a c s b y+W*H*curve a e s d y
    (gapScale x w z*β)*(top (r:=r) a c - K*H) ≤
      (∫y,ψ y ∂μ)-∑i,w i*ψ (x i) := by
  obtain ⟨W,C,h,wp,cp,hp,bar⟩ := globalMeasuredBarrier hr a c e s si sn l cj ej tc te global margin
  let R := 1+(r:ℝ)*(2*hi)
  have R1 : 1≤R := le_add_of_nonneg_right (by positivity)
  have rp := zero_lt_one.trans_le R1
  let K := (1+2*hi)*(C*R)
  have kp : 0<K := by dsimp [K]; positivity
  have kk : C*R≤K := by dsimp only [K]; nlinarith only [mul_nonneg hip.le (mul_nonneg cp.le rp.le)]
  refine ⟨W*R,K,h/R,mul_pos wp rp,kp,div_pos hp rp,?_⟩
  intro x w z H β hx hz hw ws rx rz lz hH hs bp bh
  have rh := (le_div_iff₀ rp).mp hs
  obtain ⟨V,vc,QV,_,vr,_⟩ := ClusterExactNodes.exactNodes hr x w z β H bp hx hz hw ws rx rz
  have rhr : H≤R*H := by nlinarith only [mul_le_mul_of_nonneg_right R1 hH.le]
  have vr' (y) (hy : y∈V) : |y|≤R*H := by
    apply (vr y hy).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [R]; nlinarith only [mul_le_mul_of_nonneg_left bh (Nat.cast_nonneg (α:=ℝ) r)]) hH.le
  obtain ⟨b,d,bb,db,sgn,cl⟩ := bar (R*H) (mul_pos rp hH) (by linarith only [rh]) V vc vr'
  refine ⟨b,d,bb.trans (by nlinarith only [mul_le_mul_of_nonneg_right kk hH.le]),
    db.trans (by nlinarith only [mul_le_mul_of_nonneg_right kk hH.le]),?_⟩
  intro μ hμ supp ha
  let ψ := fun y => curve a c s b y+W*(R*H)*curve a e s d y
  have it : Integrable ψ μ :=
    ((expIntegrable a c an l μ supp).add (expIntegrable s b sn l μ supp)).add
      (((expIntegrable a e an l μ supp).add (expIntegrable s d sn l μ supp)).const_mul _)
  have cl' (y : ℝ) (yh : |y|≤H) : |ψ y-((kernel x w z β).eval y)^2*top (r:=r) a c|≤
      ((kernel x w z β).eval y)^2*(C*(R*H)) := by
    rw [QV]
    simpa only [ψ,mul_assoc] using cl y (yh.trans rhr)
  have low := integrateSharp hr x w z β (top (r:=r) a c) (C*(R*H))
    bp.le hx hz hw μ ψ it ha (sgn z lz) (supp.mono (fun y hy=>sgn y hy)) (cl' z rz) (fun i=>cl' (x i) (rx i))
  have ep : (1+2*β)*(C*(R*H)) ≤ K*H := by
    dsimp only [K]
    nlinarith only [mul_le_mul_of_nonneg_right bh (show 0≤C*(R*H) by positivity)]
  have ff := mul_le_mul_of_nonneg_left (sub_le_sub_left ep (top (r:=r) a c))
    (mul_nonneg (harmonic_positive hr hx hz hw).le bp.le)
  simpa only [ψ,mul_assoc] using ff.trans low

end ClusterIntegratedLower