import MeasuredCone
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral

open Set
open scoped BigOperators
noncomputable section
namespace CompactEscape
/-! The next two simplex lemmas are adapted from K. Zhang's MIT-licensed
kinetic-rate-resolution T1.lean. The cone closure and exposed-face results below
are for the statistical problem. -/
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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A slice of a closed positive hull lying in a normalized hyperplane
recovers an actual finite convex mixture, including at a face of the cone. -/
theorem decomposition (S : Set E) (hs : IsCompact S) (hn : S.Nonempty)
    (u : E →L[ℝ] ℝ) (level : ∀ x ∈ S, u x=1)
    {v : E} (hv : v ∈ MeasuredCone.closedCone S) :
    ∃ y ∈ convexHull ℝ S, 0 ≤ u v ∧ v = (u v) • y := by
  let B := convexHull ℝ S
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (compact_hull hs)
  let K := {v : E | ∃ y ∈ B, 0 ≤ u v ∧ v = u v • y}
  have closed : IsClosed K := by
    let Z := {q : E × B | 0 ≤ u q.1 ∧ q.1 = u q.1 • (q.2:E)}
    have hZ : IsClosed Z := (isClosed_le continuous_const (u.continuous.comp continuous_fst)).inter
      (isClosed_eq continuous_fst ((u.continuous.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
    have eqn : K = Prod.fst '' Z := by
      ext x
      constructor
      · rintro ⟨y,hy,hp,he⟩; exact ⟨(x,⟨y,hy⟩),⟨hp,he⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨_,y.2,h⟩
    rw [eqn]; exact isClosedMap_fst_of_compactSpace Z hZ
  have sub : {x | MeasuredCone.SumCone S x} ⊆ K := by
    intro x hx
    induction hx with
    | zero =>
      obtain ⟨y,hy⟩ := hn
      exact ⟨y,subset_convexHull ℝ _ hy,by simp,by simp⟩
    | gen h => exact ⟨_,subset_convexHull ℝ _ h,by rw [level _ h];norm_num,by rw [level _ h,one_smul]⟩
    | @scale x a ha _ ih =>
      obtain ⟨y,hy,hp,he⟩ := ih
      refine ⟨y,hy,?_,?_⟩
      · simpa [smul_eq_mul] using mul_nonneg ha hp
      · rw [map_smul,smul_eq_mul,mul_smul]; exact congrArg (a • ·) he
    | @add x z _ _ ix iz =>
      obtain ⟨p,hp,hx,ex⟩ := ix
      obtain ⟨q,hq,hz,ez⟩ := iz
      by_cases h : u x + u z = 0
      · have hx' : u x=0 := by linarith
        have hz' : u z=0 := by linarith
        rw [hx',zero_smul] at ex
        rw [hz',zero_smul] at ez
        exact ⟨p,hp,by simp [ex,ez],by simp [ex,ez]⟩
      · have hpos : 0<u x+u z := lt_of_le_of_ne (add_nonneg hx hz) (Ne.symm h)
        let a := u x/(u x+u z)
        let b := u z/(u x+u z)
        have ab : a+b=1 := by dsimp [a,b]; field_simp
        refine ⟨a • p + b • q,(convex_convexHull ℝ S) hp hq (div_nonneg hx hpos.le)
          (div_nonneg hz hpos.le) ab,by rw [map_add];linarith,?_⟩
        rw [map_add,smul_add,smul_smul,smul_smul]
        have ea : (u x+u z)*a=u x := by dsimp [a]; field_simp
        have eb : (u x+u z)*b=u z := by dsimp [b]; field_simp
        rw [ea,eb,←ex,←ez]
  exact closure_minimal sub closed hv

theorem finite_contacts (S : Set E) (hs : IsCompact S) (hn : S.Nonempty)
    (u b : E →L[ℝ] ℝ) (level : ∀ x ∈ S, u x=1) (pos : ∀ x ∈ S, 0 ≤ b x)
    {v : E} (hv : v ∈ MeasuredCone.closedCone S) (face : b v=0) :
    v=0 ∨ ∃ m ≤ Module.finrank ℝ E+1, ∃ w : Fin m → ℝ, ∃ p : Fin m → E,
      (∀ i, 0 < w i) ∧ (∀ i, p i ∈ S ∧ b (p i)=0) ∧ ∑ i, w i • p i = v := by
  obtain ⟨y,hy,hp,he⟩ := decomposition S hs hn u level hv
  by_cases h : u v=0
  · exact Or.inl (by simpa [h] using he)
  right
  have hp' := lt_of_le_of_ne hp (Ne.symm h)
  obtain ⟨m,hm,w,p,hw,hs',_,eqn⟩ := hull_representation hy
  have byz : b y=0 := by
    have hh : b v = u v * b y := by conv_lhs => rw [he]; simp [smul_eq_mul]
    rw [face] at hh; exact (mul_eq_zero.mp hh.symm).resolve_left h
  have sum0 : ∑ i, w i * b (p i)=0 := by
    rw [←eqn,map_sum] at byz
    simpa [smul_eq_mul] using byz
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈Finset.univ) => mul_nonneg (hw i).le (pos _ (hs' i)))).mp sum0
  refine ⟨m,hm,fun i => u v*w i,p,fun i => mul_pos hp' (hw i),?_,?_⟩
  · intro i
    exact ⟨hs' i,(mul_eq_zero.mp (each i (Finset.mem_univ _))).resolve_left (hw i).ne'⟩
  · simp only [mul_smul,← Finset.smul_sum,eqn]; exact he.symm
omit [FiniteDimensional ℝ E] in
/-- Affine independence on a measured level-one slice is linear independence. -/
theorem independent_slice {ι : Type*} [Fintype ι] (p : ι → E) (u : E →L[ℝ] ℝ)
    (lev : ∀ i, u (p i)=1) (ha : AffineIndependent ℝ p) : LinearIndependent ℝ p := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have hs : ∑ i, c i=0 := by
    have H := congrArg u h
    simpa [map_sum,map_smul,smul_eq_mul,lev] using H
  apply (affineIndependent_iff_of_fintype ℝ p).mp ha c hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0:E)]
  simpa [Finset.weightedVSubOfPoint_apply] using h

/-- At a proper exposed face in dimension d, at most d−1 actual generators
are necessary. The missing direction may be the limiting central generator. -/
theorem sharp_contacts (S : Set E) (hs : IsCompact S) (hn : S.Nonempty)
    (u b : E →L[ℝ] ℝ) (level : ∀ x ∈ S, u x=1) (pos : ∀ x ∈ S, 0 ≤ b x)
    (bn : (b : E →ₗ[ℝ] ℝ) ≠ 0) {v : E} (hv : v ∈ MeasuredCone.closedCone S) (face : b v=0) :
    v=0 ∨ ∃ m, m+1 ≤ Module.finrank ℝ E ∧ ∃ w : Fin m → ℝ, ∃ p : Fin m → E,
      (∀ i, 0<w i) ∧ (∀ i, p i∈S ∧ b (p i)=0) ∧ ∑ i, w i • p i=v := by
  classical
  obtain ⟨y,hy,hp,he⟩ := decomposition S hs hn u level hv
  by_cases h : u v=0
  · exact Or.inl (by simpa [h] using he)
  right
  have hp' := lt_of_le_of_ne hp (Ne.symm h)
  obtain ⟨ι,fi,p,w,ps,ind,hw,_,eqn⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have atS (i) : p i ∈ S := ps ⟨_,rfl⟩
  have valy : b y=0 := by
    have hh : b v = u v * b y := by conv_lhs => rw [he]; simp [smul_eq_mul]
    rw [face] at hh; exact (mul_eq_zero.mp hh.symm).resolve_left h
  have sum0 : ∑ i, w i*b (p i)=0 := by
    rw [←eqn,map_sum] at valy; simpa [smul_eq_mul] using valy
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈Finset.univ) => mul_nonneg (hw i).le (pos _ (atS i)))).mp sum0
  have zeroB (i) : b (p i)=0 := (mul_eq_zero.mp (each i (Finset.mem_univ _))).resolve_left (hw i).ne'
  let K := LinearMap.ker (b : E →ₗ[ℝ] ℝ)
  let e := (Fintype.equivFin ι).symm
  let q : Fin (Fintype.card ι) → E := fun i => p (e i)
  have li : LinearIndependent ℝ q := (independent_slice q u (fun i => level _ (atS _))
    (ind.comp_embedding e.toEmbedding))
  let qq : Fin (Fintype.card ι) → K := fun i => ⟨q i,zeroB _⟩
  have lik : LinearIndependent ℝ qq := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hc' := congrArg K.subtype hc
    apply Fintype.linearIndependent_iff.mp li c
    simpa [map_sum,map_smul,qq] using hc'
  have sz : Fintype.card ι ≤ Module.finrank ℝ K := by simpa using lik.fintype_card_le_finrank
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero bn
  refine ⟨_,by change Module.finrank ℝ K+1=Module.finrank ℝ E at dim; omega,
    fun i=>u v*w (e i),q,fun i=>mul_pos hp' (hw _),fun i=>⟨atS _,zeroB _⟩,?_⟩
  simp only [q,mul_smul,← Finset.smul_sum]
  rw [e.sum_comp (fun i=>w i • p i),eqn,←he]

end CompactEscape
