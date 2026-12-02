import ClusterKernelPlan

/-! Consequences of a genuine dense physical chart: compactified means, an
escape floor away from the centre, and Bochner integrability of all physical
probability laws. The chart need only agree with a physical coordinate locally. -/
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace ClusterCompactChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem positiveFloor (K : Set ℝ) (kc : IsCompact K) (h : ℝ→ℝ) (ct : ContinuousOn h K)
    (pos : ∀x∈K,x≠0 → 0<h x) {a : ℝ} (ap : 0<a) :
    ∃m : ℝ,0<m ∧ ∀x∈K,a≤|x| → m≤h x := by
  let L := K ∩ {x : ℝ | a≤|x|}
  by_cases non : L.Nonempty
  · have cc : IsCompact L := kc.inter_right (isClosed_le continuous_const continuous_abs)
    obtain ⟨x,hx,mn⟩ := cc.exists_isMinOn non (ct.mono inter_subset_left)
    have nz : x≠0 := by intro z;have aa := hx.2; simp [z] at aa;linarith
    exact ⟨_,pos x hx.1 nz,fun y hy hh=>mn ⟨hy,hh⟩⟩
  · exact ⟨1,zero_lt_one,fun y hy hh=>False.elim (non ⟨y,hy,hh⟩)⟩

theorem escape (K D : Set ℝ) (kc : IsCompact K) (F : ℝ→E) (ct : ContinuousOn F K)
    (φ : ℝ→ℝ) (im : MapsTo φ D K)
    (inv : ∀ρ : ℝ,0<ρ → ∃δ : ℝ,0<δ ∧ ∀x∈D,|φ x|<δ → |x|<ρ)
    (u : E→L[ℝ] ℝ) (pos : ∀x∈K,x≠0→0<u (F x-F 0)) :
    ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀x∈D,ρ≤|x|→m≤u (F (φ x)-F 0) := by
  intro ρ rp
  obtain ⟨δ,dp,small⟩ := inv ρ rp
  obtain ⟨m,mp,low⟩ := positiveFloor K kc _ (u.continuous.comp_continuousOn (ct.sub continuousOn_const)) pos dp
  exact ⟨m,mp,fun x xd hx=>low _ (im xd) (le_of_not_gt (fun h=> (not_lt_of_ge hx) (small _ xd h)))⟩

theorem image_eq {n : ℕ} (W : (Fin n→ℝ)≃L[ℝ] E) (D K : Set ℝ) (kc : IsCompact K)
    (F : ℝ→E) (ct : ContinuousOn F K) (φ : ℝ→ℝ) (dense : closure (φ '' D)=K)
    (Y : ℝ→Fin n→ℝ) (val : ∀x∈D,W (Y x)=F (φ x)) :
    closure (Y '' D)=W.symm '' (F '' K) := by
  let G := fun x=>W.symm (F x)
  have cc : ContinuousOn G K := W.symm.continuous.comp_continuousOn ct
  have exactImage : G '' (φ '' D)=Y '' D := by
    ext v;constructor
    · rintro ⟨_,⟨x,xd,rfl⟩,rfl⟩;exact ⟨x,xd,by simp [G,←val x xd]⟩
    · rintro ⟨x,xd,rfl⟩;exact ⟨φ x,⟨x,xd,rfl⟩,by simp [G,←val x xd]⟩
  have cs : closure (Y '' D)=G '' K := by
    apply le_antisymm
    · apply closure_minimal _ (kc.image_of_continuousOn cc).isClosed
      rw [←exactImage]; exact image_mono (dense ▸ subset_closure)
    · rw [←dense] at cc ⊢
      exact exactImage ▸ cc.image_closure
  rw [cs,Set.image_image]

omit [NormedSpace ℝ E] in
theorem integrableLaws (D K : Set ℝ) (dmeas : MeasurableSet D) (kc : IsCompact K)
    (F Y : ℝ→E) (ct : ContinuousOn F K) (cy : ContinuousOn Y D)
    (φ : ℝ→ℝ) (im : MapsTo φ D K) (val : ∀x∈D,Y x=F (φ x))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sp : ∀ᵐ x ∂μ,x∈D) : Integrable Y μ := by
  obtain ⟨C,cb⟩ := kc.exists_bound_of_continuousOn ct
  have am := cy.aestronglyMeasurable (μ:=μ) dmeas
  rw [Measure.restrict_eq_self_of_ae_mem sp] at am
  apply Integrable.mono' (integrable_const C) am
  exact sp.mono (fun x xd=>by rw [val _ xd];exact cb _ (im xd))

end ClusterCompactChart