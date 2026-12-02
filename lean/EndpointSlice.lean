import EndpointCone
import ExponentialConfluence
open scoped BigOperators Topology
open Set
noncomputable section
namespace EndpointSlice
-- The convex hull representation and compactness lemmas below are ported from
-- the MIT-licensed Kinetic Rate Resolution T1 source (LICENSE.baseline).
/-- A dimension-bounded, positive simplex representation in the original vertices. -/
theorem hull_representation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} {y : V} (hy : y ∈ convexHull ℝ s) :
    ∃ m ≤ Module.finrank ℝ V + 1, ∃ (w : Fin m → ℝ) (p : Fin m → V),
      (∀ i, 0 < w i) ∧ (∀ i, p i ∈ s) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • p i = y := by
  classical
  obtain ⟨ι, hι, p, w, hp, hi, hw, hsum, hy'⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1), w ∘ e, p ∘ e,
    fun i => hw _, fun i => hp ⟨_, rfl⟩,
    (e.sum_comp w).trans hsum, (e.sum_comp (fun i => w i • p i)).trans hy'⟩

theorem compact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let pts (m : ℕ) := (stdSimplex ℝ (Fin m) × (Fin m → s))
  let eval (m : ℕ) (a : pts m) : V := ∑ i, a.1.1 i • (a.2 i).1
  let d := Module.finrank ℝ V + 1
  have hh : convexHull ℝ s = ⋃ m : Fin (d+1), range (eval m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m, hm, w, p, hw, hp, h1, hy'⟩ := hull_representation hy
      exact mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm⟩,
        ⟨(⟨w, fun i => (hw i).le, h1⟩, fun i => ⟨p i, hp i⟩), hy'⟩⟩
    · intro hy
      obtain ⟨m, a, rfl⟩ := mem_iUnion.mp hy
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => a.1.2.1 i) a.1.2.2
        (fun i _ => subset_convexHull ℝ _ (a.2 i).2)
  rw [hh]
  apply isCompact_iUnion
  intro m
  apply isCompact_range
  unfold eval
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

end EndpointSlice
namespace EndpointSlice
open EndpointCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem finite_normalize {S : Set E} (f : E →L[ℝ] ℝ) (δ : ℝ)
    (hf : ∀ x∈S, δ≤f x) {x : E} (h : ConeBudget.PositiveSpan S x) :
    ∃ a : ℝ, 0≤a ∧ δ*a≤f x ∧ ∃ v∈convexHull ℝ (insert 0 S), a • v=x := by
  let K := convexHull ℝ (insert 0 S)
  have h0 : (0:E)∈K := subset_convexHull ℝ _ (mem_insert _ _)
  induction h with
  | zero => exact ⟨0,le_rfl,by simp,0,h0,by simp⟩
  | gen h => exact ⟨1,zero_le_one,by simpa using hf _ h,_,subset_convexHull ℝ _ (mem_insert_of_mem _ h),one_smul _ _⟩
  | @scale x c hc h ih =>
    obtain ⟨a,ha,e,v,hv,rfl⟩ := ih
    exact ⟨c*a,mul_nonneg hc ha,by simpa [map_smul,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
      (mul_le_mul_of_nonneg_left e hc),v,hv,mul_smul _ _ _⟩
  | @add x y h1 h2 ih1 ih2 =>
    obtain ⟨a,ha,ea,v,hv,rfl⟩ := ih1
    obtain ⟨b,hb,eb,w,hw,rfl⟩ := ih2
    refine ⟨a+b,add_nonneg ha hb,by simpa [mul_add] using add_le_add ea eb,?_⟩
    by_cases e : a+b=0
    · have a0 : a=0 := by linarith
      have b0 : b=0 := by linarith
      exact ⟨0,h0,by simp [a0,b0]⟩
    · have s : a/(a+b)+b/(a+b)=1 := by field_simp
      refine ⟨_,convex_convexHull ℝ (insert 0 S) hv hw (div_nonneg ha (add_nonneg ha hb)) (div_nonneg hb (add_nonneg ha hb)) s,?_⟩
      rw [smul_add,smul_smul,smul_smul]
      field_simp

theorem compact_representation {S : Set E} (hS : IsCompact S) (f : E →L[ℝ] ℝ)
    (δ : ℝ) (hδ : 0<δ) (hf : ∀ x∈S,δ≤f x) {x : E} (hx : x∈closedSpan S) :
    ∃ a : ℝ, 0≤a ∧ ∃ v∈convexHull ℝ (insert 0 S), a • v=x := by
  let K := convexHull ℝ (insert 0 S)
  let R := (f x+1)/δ
  let C : Set E := (fun z : ℝ × E => z.1 • z.2) '' (Icc 0 R ×ˢ K)
  have hclosed : IsClosed C := ((isCompact_Icc.prod (compact_hull (hS.insert 0))).image continuous_smul).isClosed
  let V := {y : E | f y < f x+1}
  have hv : IsOpen V := isOpen_lt f.continuous continuous_const
  have hin : x∈V := by change f x<f x+1; linarith
  have H : x∈closure ({y | ConeBudget.PositiveSpan S y}∩V) := by
    apply mem_closure_iff.mpr; intro O hO hxin
    obtain ⟨z,⟨hoz,hvz⟩,hp⟩ := mem_closure_iff.mp hx (O∩V) (hO.inter hv) ⟨hxin,hin⟩
    exact ⟨z,hoz,hp,hvz⟩
  have hsub : {y | ConeBudget.PositiveSpan S y}∩V ⊆ C := by
    intro y hy
    obtain ⟨a,ha,e,v,hv',he⟩ := finite_normalize f δ hf hy.1
    refine ⟨⟨a,v⟩,⟨⟨ha,?_⟩,hv'⟩,he⟩
    apply (le_div_iff₀ hδ).2
    exact (mul_comm a δ).le.trans (e.trans hy.2.le)
  obtain ⟨⟨a,v⟩,⟨⟨ha,_⟩,hv'⟩,he⟩ := closure_minimal hsub hclosed H
  exact ⟨a,ha,v,hv',he⟩

theorem exposed_representation {S : Set E} (hS : IsCompact S) (f b : E →L[ℝ] ℝ)
    (δ : ℝ) (hδ : 0<δ) (hf : ∀ x∈S,δ≤f x) (hb : ∀ x∈S,0≤b x)
    {x : E} (hx : x∈closedSpan S) (hb0 : b x=0) :
    ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ p : Fin n → E, (∀ i,0≤w i) ∧
    (∀ i,p i=0 ∨ p i∈S ∧ b (p i)=0) ∧ (∑ i,w i • p i)=x := by
  obtain ⟨a,ha,v,hv,he⟩ := compact_representation hS f δ hδ hf hx
  by_cases h0 : a=0
  · have he0 : x=0 := by simpa [h0] using he.symm
    exact ⟨0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),by simp [he0]⟩
  obtain ⟨n,_,w,p,hw,hp,_,hs⟩ := hull_representation hv
  have hn (i : Fin n) : 0≤b (p i) := by rcases hp i with h|h; simp [h]; exact hb _ h
  have hsum : ∑ i,w i*b (p i)=0 := by
    have h : b (a • v)=b x := congrArg (fun z => b z) he
    rw [←hs,map_smul,map_sum] at h
    simpa only [map_smul,smul_eq_mul,hb0,mul_eq_zero,h0,false_or] using h
  have hi (i : Fin n) : b (p i)=0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j).le (hn j))).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp e).resolve_left (hw i).ne'
  refine ⟨n,fun i => a*w i,p,fun i => mul_nonneg ha (hw i).le,fun i => ?_,?_⟩
  · rcases hp i with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,hi i⟩
  · rw [←he,←hs,Finset.smul_sum]; simp only [smul_smul]
end EndpointSlice

