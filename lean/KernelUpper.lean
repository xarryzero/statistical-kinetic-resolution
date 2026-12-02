import KernelRemote
import KernelMeasurement
open Finset Set MeasureTheory ClusterCardinal ClusterReadings KernelMeasurement
open scoped BigOperators
noncomputable section
namespace KernelUpper

def curve {n} (f : Fin n→ℕ→ℝ→ℝ) (s : ℝ) : Fin n→ℝ := fun k=>f k 0 s
theorem physicalNormUpper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r n m : ℕ) (hr : 0<r) (lo hi radius : ℝ) (hlo : 0<lo) (hhi : lo≤hi) (rp : 0<radius) (phys : Set ℝ) (inside : ∀s,|s|≤radius → s∈phys)
    (f : Fin n→ℕ→ℝ→ℝ) (S Z : ℝ) (sp : 0<S) (zp : 0≤Z)
    (df : ∀k,KernelMoving.chain (2*r) (f k) S) (fb : ∀k y,y∈Icc (-S) S → |f k (2*r) y|≤Z)
    (W : (Fin n→ℝ) ≃L[ℝ] E) (u : Fin (2*r+1)→ℝ)
    (u0 : u 0=0) (ut : u (Fin.last (2*r))=1) (c : Fin m→ℝ) (cn : ∀j,0≤c j)
    (v : Fin m→Fin n→ℝ) (remote : ∀H : ℝ, 0<H → ∃y : Fin m→ℝ, (∀j,y j∈phys) ∧
      ∀j k,|f k 0 (y j)-v j k|≤H) :
    ∃ R K h : ℝ,1≤R ∧ 0<K ∧ 0<h ∧ ∀ (x w : Fin r→ℝ) (z H β : ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    |z|≤H → 0<H → H≤h → lo≤β → β≤hi →
    ∃ (μ : Measure ℝ) (sites : Fin (r+1)⊕Fin m→ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ y ∂μ,y∈Set.range sites) ∧ (∀j,sites j∈phys) ∧
      Function.Injective (fun j=>sites (Sum.inl j)) ∧ (∃j,sites (Sum.inl j)=z) ∧
      (∀j,|sites (Sum.inl j)|≤R*H) ∧ massScale x w z*profile β≤μ.real {z} ∧
      Integrable (fun y=>W (curve f y)) μ ∧
      ∀ω : ℝ,0≤ω → (∀k s,|s|≤R*H → |f k (2*r) s-f k (2*r) 0|≤ω) →
      ‖lawGap (fun y=>W (curve f y)) x w μ‖≤(gapScale x w z*β)*(‖W (KernelRemote.target f u c v)‖+K*(H+ω)) := by
  classical
  obtain ⟨R,M,h,R1,mp,hp,upper⟩ := KernelRemote.finiteRecovery r n m hr lo hi radius hlo hhi rp phys inside f S Z sp zp df fb u u0 ut c cn v remote
  let L := ‖(W : (Fin n→ℝ) →L[ℝ] E)‖
  let K := 1+L*M/lo
  have ln : 0≤L := norm_nonneg _
  have kp : 0<K := by dsimp [K]; positivity
  have base : L*M≤lo*K := by dsimp only [K]; field_simp; linarith only [hlo]
  refine ⟨R,K,h,R1,kp,hp,?_⟩
  intro x w z H β hx hz hw ws rx rz Hp hs lb ub
  obtain ⟨μ,sites,prob,supp,sy,yinj,anch,yr,mass,obs⟩ := upper x w z H β hx hz hw ws rx rz Hp hs lb ub
  haveI := prob
  have it : Integrable (curve f) μ := by
    have it' := IntegrableOn.of_finite (f:=curve f) (μ:=μ) (Set.finite_range sites)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem supp] at it'
  refine ⟨μ,sites,prob,supp,sy,yinj,anch,yr,mass,W.toContinuousLinearMap.integrable_comp it,?_⟩
  intro ω ωn modg
  let t := KernelRemote.target f u c v
  let X := lawGap (curve f) x w μ
  let D := gapScale x w z
  let δ := D*β
  have bp := hlo.trans_le lb
  have dp : 0<D := harmonic_positive hr hx hz hw
  have δp : 0<δ := mul_pos dp bp
  have er : ‖X-δ • t‖ ≤ M*(D*(H+ω)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    have eqn:=affineGap (curve f) x w μ it ws (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) k) 0
    simp only [ContinuousLinearMap.proj_apply,zero_add,curve] at eqn
    change |lawGap (curve f) x w μ k - δ*t k|≤_
    rw [←eqn]
    exact obs ω modg k
  have eW := W.toContinuousLinearMap.le_opNorm (X-δ • t)
  change _≤L*_ at eW
  have cap : L*M ≤ β*K := base.trans (mul_le_mul_of_nonneg_right lb kp.le)
  have nw : ‖W (δ • t)‖=δ*‖W t‖ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos δp]
  have mapgap : lawGap (fun y=>W (curve f y)) x w μ=W X := by
    simp only [lawGap,X,map_sub,map_sum,map_smul]
    exact congrArg (fun e=>e-∑i,w i • W (curve f (x i))) (W.toContinuousLinearMap.integral_comp_comm it)
  rw [mapgap]
  change ‖W X‖≤δ*(‖W t‖+K*(H+ω))
  calc
    _ ≤ ‖W (X-δ • t)‖+‖W (δ • t)‖ := by simpa only [map_sub,sub_add_cancel] using norm_add_le (W X-W (δ • t)) (W (δ • t))
    _ ≤ L*(M*(D*(H+ω)))+δ*‖W t‖ := by rw [nw]; exact add_le_add_right (eW.trans (mul_le_mul_of_nonneg_left er ln)) _
    _ ≤ _ := by dsimp only [δ]; nlinarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg dp.le (add_nonneg Hp.le ωn))]

end KernelUpper