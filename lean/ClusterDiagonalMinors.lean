import EndpointBinet
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! For arbitrary independent channel precisions, a global potential has
one sign exactly when every nonsingular subgrid potential has that sign.
Zero precision occurs only inside the necessity proof as a limit. -/
open Finset Matrix Filter
open scoped Topology BigOperators
noncomputable section
namespace ClusterDiagonalMinors
variable {J N : Type*} [Fintype J] [DecidableEq J] [Fintype N]
def rows (w : N→ℝ) (A : Matrix N J ℝ) : Matrix N J ℝ := fun i j=>w i*A i j

def gram (w : N→ℝ) (A B : Matrix N J ℝ) : Matrix J J ℝ := A.transpose * rows w B

omit [Fintype N] in
theorem minor_rows (w : N→ℝ) (A : Matrix N J ℝ) (p : J→N) :
    EndpointBinet.minorRows (rows w A) p=(∏i,w (p i))*EndpointBinet.minorRows A p := by
  change (Matrix.of fun i j=>w (p i)*(A.submatrix p id) i j).det=_
  exact det_mul_column _ _

theorem weightedBinet (w : N→ℝ) (A B : Matrix N J ℝ) :
    (Fintype.card (Equiv.Perm J):ℝ)*(gram w A B).det=
    ∑p : J→N,(∏i,w (p i))*(EndpointBinet.minorRows A p*EndpointBinet.minorRows B p) := by
  rw [gram,←EndpointBinet.cauchy_binet]
  apply sum_congr rfl;intro p _
  rw [minor_rows];ring

omit [Fintype N] in
theorem indexInjective (A : Matrix N J ℝ) (p : J→N) (nz : EndpointBinet.minorRows A p≠0) :
    Function.Injective p := by
  contrapose! nz
  obtain ⟨i,j,he,hn⟩ : ∃i j,p i=p j∧i≠j := by simpa [Function.Injective] using nz
  exact det_zero_of_row_eq hn (by ext k;simp [he])

omit [DecidableEq J] in
theorem maskGram (A B : Matrix N J ℝ) (p : J→N) (inj : Function.Injective p) [DecidableEq N] :
    gram (fun i=>if i∈univ.image p then 1 else 0) A B =
    (A.submatrix p id).transpose * B.submatrix p id := by
  ext i j
  simp only [gram,mul_apply,transpose_apply,rows,submatrix_apply,id_eq]
  rw [←sum_image (f:=fun a=>A a i * B a j) (s:=univ) (g:=p) (fun _ _ _ _ h=>inj h)]
  calc _ = ∑a∈univ.image p,A a i*((if a∈univ.image p then 1 else 0)*B a j) := by
             symm;apply sum_subset (subset_univ _) 
             intro a _ ha;simp [ha]
       _ = _ := sum_congr rfl (fun a ha=>by simp [ha])

theorem gramPos (A : Matrix N J ℝ) (full : ∃p : J→N,EndpointBinet.minorRows A p≠0)
    {w : N→ℝ} (wp : ∀i,0<w i) : 0<(gram w A A).det := by
  obtain ⟨p,nz⟩ := full
  have pos := sum_pos' (s:=univ) (f:=fun p : J→N=>(∏i,w (p i))*
    (EndpointBinet.minorRows A p*EndpointBinet.minorRows A p))
    (fun q _=>mul_nonneg (prod_nonneg (fun i _=>(wp _).le)) (mul_self_nonneg _))
    ⟨p,mem_univ p,mul_pos (prod_pos (fun i _=>wp _)) (mul_self_pos.mpr nz)⟩
  rw [←weightedBinet] at pos
  exact pos_of_mul_pos_right pos (Nat.cast_nonneg _)

theorem mixed_positive_iff (A B : Matrix N J ℝ) :
    (∀w : N→ℝ,(∀i,0<w i) → 0≤(gram w A B).det) ↔
      ∀p : J→N,EndpointBinet.minorRows A p≠0 →
        0≤EndpointBinet.minorRows A p*EndpointBinet.minorRows B p := by
  classical
  constructor
  · intro all p nz
    let w₀ : N→ℝ := fun i=>if i∈univ.image p then 1 else 0
    let w : ℝ→N→ℝ := fun h i=>w₀ i+h
    have wpos (h : ℝ) (hp : 0<h) (i : N) : 0<w h i := by dsimp [w,w₀];split <;> linarith
    have cont : Continuous (fun h : ℝ=>(gram (w h) A B).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      change Continuous (fun h : ℝ=>∑k,A k i*((w₀ k+h)*B k j))
      fun_prop
    have hn : 0≤(gram (w 0) A B).det :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds : Tendsto (fun _:ℝ=>(0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)))
        (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin] with h hh;exact all _ (wpos h hh))
    have wp0 : w 0=w₀ := by funext i;simp [w]
    rw [wp0,maskGram _ _ _ (indexInjective _ _ nz),det_mul,det_transpose] at hn
    exact hn
  · intro all w wp
    have nn (p : J→N) : 0≤EndpointBinet.minorRows A p*EndpointBinet.minorRows B p := by
      by_cases nz : EndpointBinet.minorRows A p=0
      · simp [nz]
      · exact all p nz
    have sm := sum_nonneg (s:=univ) (fun p _=>mul_nonneg (prod_nonneg (s:=univ) (fun i _=>(wp (p i)).le)) (nn p))
    rw [←weightedBinet] at sm
    exact nonneg_of_mul_nonneg_right sm (by exact_mod_cast Fintype.card_pos)

end ClusterDiagonalMinors