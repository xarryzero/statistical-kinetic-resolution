import CubicUnique
open Set MeasureTheory Filter Metric
noncomputable section
namespace CubicAttainment
open CubicRates CubicLaw CubicFinite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem exact (W : (Fin 3→ℝ) ≃ₗ[ℝ] E) (a : ℝ) {τ q lam : ℝ}
    (tp : 0<τ) (qp : 0≤q) (lp : 0<lam) (la : lam<1) (hn : encode τ a q≠0) :
    let h := encode τ a q
    let T := curve (u W a) (v W a) (w W)
    let d := infDist 0 (means (raw W τ a) (Ici 0) q lam)
    let opt := fun μ : Measure ℝ => IsProbabilityMeasure μ ∧
      (∀ᵐy ∂μ,y∈Icc (-a) (1-a)) ∧ lam≤μ.real {h} ∧ ‖∫y,T y ∂μ‖=d
    ∃μ : Measure ℝ, opt μ ∧ (∀ν,opt ν → ν=μ) ∧
      ((∃m∈means (raw W τ a) (Ici 0) q lam, ‖m‖=d) ↔ μ {-a}=0) := by
  let h := encode τ a q
  let T := curve (u W a) (v W a) (w W)
  let I := Icc (-a) (1-a)
  let J := Ioc (-a) (1-a)
  let P := means (raw W τ a) (Ici 0) q lam
  let d := infDist 0 P
  have ct : Continuous T := by unfold T curve;fun_prop
  have rc : P=means T J h lam := by rw [show P=means (raw W τ a) _ _ _ by rfl,CubicRates.reading];exact coordinate T ct tp a q lam
  have phy := RateCoordinates.imagePhysical tp qp
  have hh : h∈J := ⟨by dsimp [h,encode];linarith only [phy.1],sub_le_sub_right phy.2 _⟩
  obtain ⟨_,hd⟩ := CubicPhysical.hulls ct lp la hh
  have dc : d=infDist 0 (dataHull T lam h (-a) (1-a)) := by
    change infDist 0 P=_
    rw [rc,hd,infDist_closure]
  obtain ⟨_,_,_,_,⟨μ,pr,sm,am,eq⟩,me,_⟩ := CubicRates.exact W a tp qp lp la hn
  have ez : ‖∫y,T y ∂μ‖=d := by rwa [eq] at me
  letI := pr
  let first := ((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0).comp W.symm.toLinearMap).toContinuousLinearMap
  let second := (((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 1)-
    (2*a) • (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0)).comp W.symm.toLinearMap).toContinuousLinearMap
  have f1 (y : ℝ) : first (T y)=y := by simp [first,T,curve,u,v,w]
  have f2 (y : ℝ) : second (T y)=y^2 := by simp [second,T,curve,u,v,w];ring
  have unique (ν : Measure ℝ) [IsProbabilityMeasure ν] (sv : ∀ᵐy ∂ν,y∈I)
      (av : lam≤ν.real {h}) (ez' : ‖∫y,T y ∂ν‖=d) : ν=μ :=
    CubicUnique.laws _ _ _ first second f1 f2 lp la hn (hh.1.trans_le hh.2)
      ν μ sv sm av am (ez'.trans dc) (ez.trans dc)
  refine ⟨μ,⟨pr,sm,am,ez⟩,?_,?_⟩
  · rintro ν ⟨p,s,m,e⟩
    letI := p
    exact unique ν s m e
  · change (∃m∈P,‖m‖=d) ↔ μ {-a}=0
    rw [rc]
    constructor
    · rintro ⟨_,⟨ν,pr',s,m,rfl⟩,ee⟩
      letI := pr'
      have eqν := unique ν (s.mono (fun _ hy=>Ioc_subset_Icc_self hy)) m ee
      have out := s.mono (fun y hy=>show y≠-a from hy.1.ne')
      simpa only [eqν,not_not] using ae_iff.mp out
    · intro zero
      have no : ∀ᵐy ∂μ, y≠-a := by apply ae_iff.mpr;simpa only [not_not] using zero
      exact ⟨_,⟨μ,pr,sm.and no |>.mono (fun _ ⟨hy,n⟩=>⟨lt_of_le_of_ne hy.1 n.symm,hy.2⟩),am,rfl⟩,ez⟩

end CubicAttainment
#print axioms CubicAttainment.exact
