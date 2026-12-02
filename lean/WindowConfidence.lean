import CompactEscape
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace WindowConfidence
/-! General continuous measurements and compact convex uncertainty regions.
The marked-hull representation adapts the MIT-licensed compact box proof by
K. Zhang (see LICENSE.baseline). The feasible set here has arbitrary shape. -/
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def mark (f : X → E) (J : Set X) : Set (E×ℝ) :=
  Set.range (fun x => (f x,(0:ℝ))) ∪ (fun x => (f x,(1:ℝ))) '' J
def values (f : X → E) (L : Set E) (J : Set X) :=
  {y : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∫ x, f x ∂μ) ∈ L ∧ μ.real J = y}
def dual (f : X → E) (L : Set E) (J : Set X) := {u : ℝ | ∃ c : ℝ, ∃ b : E →L[ℝ] ℝ,
    (∀ x, J.indicator (fun _ => (1:ℝ)) x ≤ c+b (f x)) ∧ ∀ v ∈ L, c+b v ≤ u}

set_option linter.unusedSectionVars false in
theorem compact_mark (f : X → E) (hc : Continuous f) {J : Set X} (hJ : IsClosed J) :
    IsCompact (mark f J) := (isCompact_range (hc.prodMk continuous_const)).union
      (hJ.isCompact.image (hc.prodMk continuous_const))

theorem law_mem (f : X → E) (hc : Continuous f) {J : Set X} (hJ : IsClosed J)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ x,f x ∂μ, μ.real J) ∈ convexHull ℝ (mark f J) := by
  classical
  let g := J.indicator (fun _ => (1:ℝ))
  have hi := hc.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace f)
  have hj : Integrable g μ := (integrable_const _).indicator hJ.measurableSet
  have hh x : (f x,g x) ∈ mark f J := by
    by_cases hx : x∈J
    · exact Or.inr ⟨x,hx,by simp [g,hx]⟩
    · exact Or.inl ⟨x,by simp [g,hx]⟩
  have H := (convex_convexHull ℝ _).integral_mem (CompactEscape.compact_hull (compact_mark f hc hJ)).isClosed
    (Filter.Eventually.of_forall (fun x => subset_convexHull ℝ _ (hh x))) (hi.prodMk hj)
  convert H using 1
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm (hi.prodMk hj))
  · have e := (ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm (hi.prodMk hj)
    simpa [g,integral_indicator hJ.measurableSet] using e

def atom {k : ℕ} (w : Fin k → NNReal) (p : Fin k → X) :=
  ∑ i, (w i : ENNReal) • Measure.dirac (p i)

set_option linter.unusedSectionVars false in
theorem integrate_atoms {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {k : ℕ} (w : Fin k → NNReal) (x : Fin k → X) (v : X → G) :
    ∫ u,v u ∂atom w x = ∑ i, (w i : ℝ) • v (x i) := by
  unfold atom
  rw [integral_finset_sum_measure (fun i _ => integrable_dirac.smul_measure (c:=(w i:ENNReal)) ENNReal.coe_ne_top)]
  simp [integral_smul_measure]

theorem represent (f : X → E) {J : Set X} (hJ : IsClosed J) {v : E × ℝ}
    (hv : v∈convexHull ℝ (mark f J)) :
    ∃ k ≤ Module.finrank ℝ E+2, ∃ (w : Fin k→NNReal) (x : Fin k→X),
      IsProbabilityMeasure (atom w x) ∧ (∫ u,f u ∂atom w x)=v.1 ∧ v.2 ≤ (atom w x).real J := by
  classical
  obtain ⟨k,hk,w,p,wp,ps,ws,eq⟩ := CompactEscape.hull_representation hv
  have get i : ∃ x, f x=(p i).1 ∧ (p i).2 ≤ J.indicator (fun _ => (1:ℝ)) x := by
    rcases ps i with ⟨x,hx⟩|⟨x,hx,he⟩
    · refine ⟨x,congrArg Prod.fst hx,?_⟩
      rw [←hx]; by_cases h : x∈J <;> simp [h]
    · exact ⟨x,congrArg Prod.fst he,by simp [←he,hx]⟩
  choose x fx gx using get
  let W : Fin k → NNReal := fun i => ⟨w i,(wp i).le⟩
  have one : ∑ i,W i = 1 := NNReal.eq (by simpa [W] using ws)
  refine ⟨k,by simpa [Module.finrank_prod,Nat.add_assoc] using hk,W,x,⟨?_⟩,?_,?_⟩
  · simp [atom,Measure.finset_sum_apply,one,←ENNReal.coe_finset_sum]
  · rw [integrate_atoms]; simpa only [W,fx,Prod.fst_sum,Prod.smul_fst] using congrArg Prod.fst eq
  · rw [← integral_indicator_one hJ.measurableSet,integrate_atoms]
    have e := congrArg Prod.snd eq
    simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul] at e
    rw [←e]; apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (gx i) (wp i).le

omit [FiniteDimensional ℝ E] in
theorem split_form (b : (E × ℝ) →L[ℝ] ℝ) (x : E) (y : ℝ) :
    b (x,y)=b (x,0)+y*b (0,1) := by
  have h : (x,y)=(x,0)+y • ((0:E),1) := by ext <;> simp
  rw [h,map_add,map_smul]; rfl

theorem sharp (f : X → E) (hc : Continuous f) {L : Set E} (lc : IsCompact L) (lv : Convex ℝ L)
    {J : Set X} (hJ : IsClosed J) (feas : (values f L J).Nonempty) :
    ∃ A : ℝ, IsGreatest (values f L J) A ∧ IsGLB (dual f L J) A ∧
      ∃ k ≤ Module.finrank ℝ E+2, ∃ (w : Fin k→NNReal) (x : Fin k→X),
        IsProbabilityMeasure (atom w x) ∧ (∫ y,f y ∂atom w x)∈L ∧ (atom w x).real J=A := by
  classical
  let H := convexHull ℝ (mark f J)
  have Hc : IsCompact H := CompactEscape.compact_hull (compact_mark f hc hJ)
  let P := H ∩ (Prod.fst ⁻¹' L)
  have Pc : IsCompact P := Hc.inter_right (lc.isClosed.preimage continuous_fst)
  obtain ⟨_,ν,hν,hL,rfl⟩ := feas
  letI := hν
  obtain ⟨v,hv,maxi⟩ := Pc.exists_isMaxOn (f := Prod.snd) (show P.Nonempty from ⟨_,law_mem f hc hJ ν,hL⟩)
      continuous_snd.continuousOn
  obtain ⟨k,hk,w,x,hμ,eq,ge⟩ := represent f hJ hv.1
  letI := hμ
  have mem : (∫ y,f y ∂atom w x)∈L := eq ▸ hv.2
  have Hmax (μ : Measure X) [IsProbabilityMeasure μ] (h : (∫ x,f x ∂μ)∈L) : μ.real J ≤ v.2 :=
    maxi ⟨law_mem f hc hJ μ,h⟩
  have ate := le_antisymm (Hmax _ mem) ge
  refine ⟨v.2,⟨⟨_,hμ,mem,ate⟩,?_⟩,⟨?_,?_⟩,k,hk,w,x,hμ,mem,ate⟩
  · rintro u ⟨μ,hp,hs,rfl⟩; letI := hp; exact Hmax μ hs
  · rintro u ⟨c,b,dom,cap⟩
    have hi := hc.integrable_of_hasCompactSupport (μ:=atom w x) (HasCompactSupport.of_compactSpace f)
    have m := integral_mono ((integrable_const (1:ℝ)).indicator hJ.measurableSet)
      ((integrable_const c).add (b.integrable_comp hi)) dom
    simp only [Pi.add_apply,integral_add (integrable_const c) (b.integrable_comp hi),
      integral_const,measureReal_univ_eq_one,one_smul,b.integral_comp_comm hi] at m
    have unit : (∫ x, J.indicator (fun _ => (1:ℝ)) x ∂atom w x)=(atom w x).real J :=
      integral_indicator_one hJ.measurableSet
    rw [unit,ate] at m
    exact m.trans (cap _ mem)
  · intro B low
    apply le_of_not_gt
    intro more
    let a := (B+v.2)/2
    have av : v.2<a := by dsimp [a];linarith
    have ab : a<B := by dsimp [a];linarith
    have disj : Disjoint H (L ×ˢ ({a}:Set ℝ)) := Set.disjoint_left.mpr (by
      intro p hp hs
      have e : p.2=a := hs.2
      have m : p.2 ≤ v.2 := maxi ⟨hp,hs.1⟩
      linarith)
    obtain ⟨b,s,t,hsmall,st,hlarge⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) Hc (lv.prod (convex_singleton a)) (lc.isClosed.prod isClosed_singleton) disj
    have cond := (hsmall v hv.1).trans ((st).trans (hlarge (v.1,a) ⟨hv.2,rfl⟩))
    change b (v.1,v.2)<b (v.1,a) at cond
    rw [split_form,split_form b v.1 a] at cond
    have bp : 0<b (0,1) := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr av.le) hn]
    let q := b.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let score : E →L[ℝ] ℝ := (-(b (0,1))⁻¹) • q
    have ev (y) : score y = -b (y,0)/b (0,1) := by simp [score,q,div_eq_inv_mul]
    have cert : a ∈ dual f L J := by
      refine ⟨s/b (0,1),score,?_,?_⟩
      · intro y
        let h := J.indicator (fun _ => (1:ℝ)) y
        have hy : (f y,h) ∈ mark f J := by
          by_cases e : y∈J
          · exact Or.inr ⟨y,e,by simp [h,e]⟩
          · exact Or.inl ⟨y,by simp [h,e]⟩
        have A := hsmall _ (subset_convexHull ℝ _ hy)
        rw [split_form] at A
        rw [ev,←add_div]; exact (le_div_iff₀ bp).mpr (by change h*b (0,1) ≤ _;linarith)
      · intro y hy
        have A := hlarge (y,a) ⟨hy,rfl⟩
        rw [split_form] at A
        rw [ev,←add_div];exact (div_le_iff₀ bp).mpr (by linarith)
    exact (not_le.mpr ab) (low cert)
/-- A calibrated observation event covers every closed query simultaneously, including
queries selected after seeing the readings. No measurability of an uncountable supremum
is needed: the same measurable event witnesses the assertion for every query. -/
theorem simultaneous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    {good : Set Ω} (mg : MeasurableSet good) (cov : 1-α ≤ P.real good)
    (f : X → E) (hc : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ]
    (regions : Ω → Set E) (compact : ∀ w∈good, IsCompact (regions w))
    (convex : ∀ w∈good, Convex ℝ (regions w))
    (capture : ∀ w∈good, (∫ x,f x ∂μ)∈regions w) :
    ∃ s : Set Ω, MeasurableSet s ∧ 1-α ≤ P.real s ∧ ∀ w∈s, ∀ J : Set X, IsClosed J →
      μ.real J ≤ sSup (values f (regions w) J) := by
  refine ⟨good,mg,cov,?_⟩
  intro w hw J hJ
  have mem : μ.real J ∈ values f (regions w) J := ⟨μ,inferInstance,capture w hw,rfl⟩
  obtain ⟨A,g,_⟩ := sharp f hc (compact w hw) (convex w hw) hJ ⟨_,mem⟩
  rw [g.csSup_eq]
  exact g.2 mem
end WindowConfidence
