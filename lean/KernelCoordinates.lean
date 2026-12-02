import KernelNaturalLower
import ClusterCompactChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set Finset Filter MeasureTheory KernelDesign
open scoped Topology BigOperators
noncomputable section
namespace KernelCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coord {n} (W : (Fin n→ℝ)≃L[ℝ] E) (k : Fin n) : E→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) k).comp W.symm.toContinuousLinearMap

def raw {n} (W : (Fin n→ℝ)≃L[ℝ] E) (Y : ℝ→E) (U : Set ℝ) (k : Fin n) :=
  affine Y U (coord W k) 0

theorem value {n} (W : (Fin n→ℝ)≃L[ℝ] E) (Y : ℝ→E) (U : Set ℝ) (x : ℝ) :
    W (KernelUpper.curve (raw W Y U) x)=Y x := by
  have eqn : KernelUpper.curve (raw W Y U) x=W.symm (Y x) := by
    funext k; simp [KernelUpper.curve,raw,aff_value,coord]
  rw [eqn,W.apply_symm_apply]

theorem jets {n} (W : (Fin n→ℝ)≃L[ℝ] E) (Y : ℝ→E) (U : Set ℝ) (j : ℕ) :
    B Y U j=W (fun k=>raw W Y U k j 0/(j.factorial:ℝ)) := by
  apply W.symm.injective
  rw [W.symm_apply_apply]
  simp [B,ClusterBanachTaylor.J,raw,affine,A,coord,div_eq_inv_mul]
  rfl

theorem mod_bound {n} (W : (Fin n→ℝ)≃L[ℝ] E) (Y : ℝ→E) (U : Set ℝ) (m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀k y,|raw W Y U k m y-raw W Y U k m 0|≤C*‖A Y U m y-A Y U m 0‖ := by
  let C:=1+∑k,‖coord W k‖
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro k y
  apply (aff_mod Y U (coord W k) 0 m y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (single_le_sum (fun j _=>norm_nonneg (coord W j)) (mem_univ k)).trans (by dsimp [C]; linarith)

theorem bounded {n M : ℕ} (W : (Fin n→ℝ)≃L[ℝ] E) (Y : ℝ→E) (U : Set ℝ)
    (ou : IsOpen U) (reg : ContDiffOn ℝ M Y U) (R : ℝ) (ins : Icc (-R) R⊆U) :
    ∃Z : ℝ,0<Z ∧ ∀k y,y∈Icc (-R) R → |raw W Y U k M y|≤Z := by
  choose C cp cb using fun k=>KernelNaturalLower.compactBound (F:=raw W Y U k M) isCompact_Icc
    ((aff_cont Y U ou reg (coord W k) 0).mono ins)
  let Z:=1+∑j,C j
  have zp : 0<Z := by dsimp [Z]; linarith only [sum_nonneg (s:=univ) (fun j _=>(cp j).le)]
  refine ⟨Z,zp,?_⟩
  intro k y hy
  have b := (single_le_sum (fun j _=>(cp j).le) (mem_univ k))
  simpa only [Real.norm_eq_abs] using (cb k y hy).trans (b.trans (show _≤Z by dsimp [Z]; linarith))
end KernelCoordinates