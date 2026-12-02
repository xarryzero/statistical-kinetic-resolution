import CubicLaw
import PhysicalDecision

open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal
noncomputable section
namespace CubicPhysical
open CubicFinite CubicLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem twoAtoms (T : ℝ→E) (I : Set ℝ) {h y lam : ℝ}
    (hh : h∈I) (hy : y∈I) (lp : 0<lam) (la : lam<1) : mix T lam h y∈means T I h lam := by
  let a := ENNReal.ofReal lam
  let b := ENNReal.ofReal (1-lam)
  let μ := a • Measure.dirac h+b • Measure.dirac y
  have ap := lp.le
  have bp := (sub_pos.mpr la).le
  have ss : a+b=1 := by rw [show a+b=_ by rfl,←ENNReal.ofReal_add ap bp];norm_num
  have prob : IsProbabilityMeasure μ := ⟨by simpa [μ,Measure.add_apply,Measure.smul_apply] using ss⟩
  letI := prob
  refine ⟨μ,prob,?_,?_,?_⟩
  · rw [show μ=_ by rfl,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hh) _,
      Measure.ae_smul_measure (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hy) _⟩
  · have le : a≤μ {h} := by simp [μ,Measure.add_apply,Measure.smul_apply]
    exact (show a.toReal=lam from ENNReal.toReal_ofReal ap) ▸ ENNReal.toReal_mono (measure_ne_top μ _) le
  · rw [show μ=_ by rfl, integral_add_measure (integrable_dirac.smul_measure (by simp [a]))
      (integrable_dirac.smul_measure (by simp [b])),integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
    simp [a,b,ap,bp,mix]

variable [MeasurableSpace E] [BorelSpace E]

theorem hulls {T : ℝ→E} (ct : Continuous T) {lam h L U : ℝ}
    (lp : 0<lam) (la : lam<1) (hh : h∈Ioc L U) :
    dataHull T lam h L U=means T (Icc L U) h lam ∧
    dataHull T lam h L U=closure (means T (Ioc L U) h lam) := by
  let H := dataHull T lam h L U
  let c := means T (Icc L U) h lam
  let p := means T (Ioc L U) h lam
  have ch : c⊆H := by
    rintro _ ⟨μ,hp,s,m,rfl⟩
    letI := hp
    exact memHull ct lp la s m
  have pc : p⊆c := by
    rintro _ ⟨μ,hp,s,m,rfl⟩
    exact ⟨μ,hp,s.mono (fun _ hy=>Ioc_subset_Icc_self hy),m,rfl⟩
  obtain ⟨B,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn ct.continuousOn (s:=Icc L U)
  have cv : Convex ℝ c := PhysicalDecision.convex_alternatives _ _ ct.measurable bd _ _
  have pv : Convex ℝ p := PhysicalDecision.convex_alternatives _ _ ct.measurable
    (fun _ hy=>bd _ (Ioc_subset_Icc_self hy)) _ _
  have hc : H⊆c := convexHull_min (by rintro _ ⟨y,hy,rfl⟩;exact twoAtoms _ _ (Ioc_subset_Icc_self hh) hy lp la) cv
  have rc : Continuous (mix T lam h) := continuous_const.add (ct.const_smul _)
  have cl : IsClosed H := (CompactEscape.compact_hull (isCompact_Icc.image rc)).isClosed
  have hp : H⊆closure p := by
    apply convexHull_min _ pv.closure
    rintro _ ⟨y,hy,rfl⟩
    have yy : y∈closure (Ioc L U) := by rwa [closure_Ioc (hh.1.trans_le hh.2).ne]
    exact map_mem_closure rc yy (fun x hx=>twoAtoms _ _ hh hx lp la)
  exact ⟨hc.antisymm ch,hp.antisymm (closure_minimal (pc.trans ch) cl)⟩

theorem exact (u v w : E) (second : E→ₗ[ℝ]ℝ)
    (su : second u=0) (sv : second v=1) (sw : second w=0)
    {lam h L U : ℝ} (lp : 0<lam) (la : lam<1) (hn : h≠0) (hh : h∈Ioc L U) :
    let T := curve u v w
    ∃l∈({L,U}:Set ℝ),∃s∈Icc L U,
      branch T lam h l s ∈ means T (Icc L U) h lam ∧
      ‖branch T lam h l s‖=infDist 0 (means T (Ioc L U) h lam) ∧
      ∀e∈({L,U}:Set ℝ),∀t∈Icc L U,‖branch T lam h l s‖^2≤‖branch T lam h e t‖^2 := by
  let T := curve u v w
  have ct : Continuous T := by unfold T curve;fun_prop
  obtain ⟨h1,h2⟩ := hulls ct lp la hh
  obtain ⟨l,hl,s,hs,mem,sm⟩ := CubicFinite.exact u v w second su sv sw lp la hn (hh.1.trans_le hh.2)
  let X := branch T lam h l s
  change ∃l∈({L,U}:Set ℝ), ∃s∈Icc L U, _
  refine ⟨l,hl,s,hs,h1 ▸ mem,?_,?_⟩
  · rw [←infDist_closure,←h2]
    apply le_antisymm
    · apply (le_infDist (nonempty_of_mem mem)).2
      intro x hx
      simpa [dist_zero_left] using (sq_le_sq₀ (norm_nonneg X) (norm_nonneg x)).mp (sm x hx)
    · simpa using infDist_le_dist_of_mem (x:=(0:E)) mem
  · intro e he t ht
    have ec : e∈Icc L U := by rcases he with a|a <;> rcases a with rfl <;> exact ⟨by simp [(hh.1.trans_le hh.2).le],by simp [(hh.1.trans_le hh.2).le]⟩
    exact sm _ (inHull T la ec ht (CubicClip.exact _ _ (1-lam) (sub_nonneg.mpr la.le)).1)

end CubicPhysical
#print axioms CubicPhysical.exact

