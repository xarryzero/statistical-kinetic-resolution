import ClusterSupport

/-! A realizable witness for arbitrary physical times and whitening, with an
explicit n−2r bound on remote sites and uniform O(H) local support. -/
open Set Finset Metric MeasureTheory ClusterPlan ClusterDesignDistance ClusterRateBasis
open ClusterCardinal ClusterPhysicalDistance
open scoped BigOperators
noncomputable section
namespace ClusterPhysicalSites
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem finiteWitness {n r} (hr : 0<r) (hn : 2*r≤n) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (c : ℝ) (cp : 0<c) (W : (Fin n→ℝ) ≃L[ℝ] E)
    (lo hi : ℝ) (lop : 0<lo) (lh : lo≤hi) (hi1 : hi<1) :
    let f := PhysicalCollision.expDesign t W.toContinuousLinearMap
    let g := PhysicalCollision.gamma (2*r) (PhysicalCollision.expJet t W.toContinuousLinearMap c) (Ici 0) f c
    ∃ m : ℕ,m≤n-2*r ∧ ∃ R K h : ℝ,1≤R ∧ 0<K ∧ 0<h ∧
      ∀ (x w : Fin r→ℝ) (z H lam : ℝ), Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) →
      (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → 0<H → H≤h → lo≤lam → lam≤hi →
      ∃(μ : Measure ℝ)(site : Fin (r+1)⊕Fin m→ℝ), IsProbabilityMeasure μ ∧
        (∀ᵐ y ∂μ,y∈Set.range site) ∧ (∀j,0≤site j) ∧ Function.Injective (fun j=>site (Sum.inl j)) ∧
        (∃j,site (Sum.inl j)=c+z) ∧ (∀j,|site (Sum.inl j)-c|≤R*H) ∧
        massScale x w z*lam≤μ.real {c+z} ∧
        dist (∑i,w i • f (c+x i)) (∫k,f k ∂μ)≤(lam/(1-lam))*gapScale x w z*(g+K*H) := by
  dsimp only
  let A := offset t c W
  let a := fun i=>-t i
  obtain ⟨p⟩ := getPlan hr t ti tp hn A (-c)
  have count := ClusterSupport.contactBound (by omega : 0<2*r) (even_two_mul _) hn t ti tp A _ p
  let v := fun i=>ClusterSlice.power t (p.nodes i)
  have remote (H : ℝ) (hp : 0<H) : ∃y : Fin p.q→ℝ,(∀j,-c≤y j) ∧ ∀j k,|Real.exp (a k*y j)-v j k|≤H := by
    choose y hy ey using (fun i=>ClusterSlice.finiteApprox t tp (-c) (p.limits i) H hp)
    exact ⟨y,hy,ey⟩
  have fit : ClusterRemoteUpper.target a (fun _=>1) p.nuisance p.weights v =
      shiftJet t p.nuisance+∑i,p.weights i • ClusterSlice.response t (p.nodes i) := by
    funext i
    simp only [ClusterRemoteUpper.target,ClusterLocalUpper.jet,a,shiftJet,one_mul,mul_one,Pi.add_apply,
      sum_apply,Pi.smul_apply,smul_eq_mul,ClusterSlice.response,Pi.sub_apply,v]
  have bound := ClusterSharpDistance.physicalNormUpper r n p.q hr (lo/(1-lo)) (hi/(1-hi)) (-c)
    (div_pos lop (sub_pos.mpr (lh.trans_lt hi1))) (ClusterTheoremOne.oddsMono lh hi1) (by linarith)
    a A p.nuisance p.mass p.highest p.weights (fun i=>(p.positive i).le) v remote
  have eg := physicalGamma (by omega : 0<2*r) (even_two_mul r) t c W
  rw [eg,gamma_eq (by omega) t tp A _ p]
  obtain ⟨R,K,h,R1,Kp,hp,B⟩ := bound
  refine ⟨p.q,count,R,K,h,R1,Kp,hp,?_⟩
  intro x w z H lam hx hz hw ws rx rz Hp Hs lb ub
  obtain ⟨μ,s,pr,su,phy,inj,anchor,loc,mass,bd⟩ := B x w z H (lam/(1-lam)) hx hz hw ws rx rz Hp Hs
    (ClusterTheoremOne.oddsMono lb (ub.trans_lt hi1)) (ClusterTheoremOne.oddsMono ub hi1)
  letI := pr
  let site := fun j=>c+s j
  have hs : ∀ᵐ y ∂μ,-c≤y := su.mono (fun _ ⟨j,e⟩=>e ▸ phy j)
  have supp : ∀ᵐ y ∂shift c μ,y∈Set.range site := by
    apply (ae_map_iff (measurableShift c).aemeasurable (Set.finite_range site).measurableSet).2
    exact su.mono (fun _ ⟨j,e⟩=>⟨j,congrArg (c+·) e⟩)
  refine ⟨shift c μ,site,shiftProb ..,supp,(fun j=>by have := phy j; dsimp [site]; linarith),
    (fun i j eq=>inj (add_left_cancel eq)),?_,?_,?_,?_⟩
  · obtain ⟨j,eq⟩ := anchor
    exact ⟨j,congrArg (c+·) eq⟩
  · intro j; simpa [site] using loc j
  · rw [shiftAtom]
    simpa only [ClusterTheoremOne.profileOdds (ub.trans_lt hi1)] using mass
  · rw [dist_comm,dist_eq_norm,measuredMean t tp c W μ hs,reference,←map_sub]
    rw [fit,p.fit,mul_comm (gapScale x w z)] at bd
    exact bd

end ClusterPhysicalSites