import ClusterDiagonalCriterion
import ClusterJetCriterion

/-! On a diagonal noise design the subgrid interpolation test is necessary
and sufficient for the full physical cone distance to equal the local
highest-jet residual, simultaneously for all positive precisions. -/
open Finset Matrix Set Metric
open scoped BigOperators InnerProductSpace
noncomputable section
namespace ClusterDiagonalGeometry
open ClusterDiagonalMinors ClusterDiagonalCriterion EndpointBinet
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def white (w y : I→ℝ) : EuclideanSpace ℝ I := (WithLp.equiv 2 _).symm (fun i=>Real.sqrt (w i)*y i)
def col (A : Matrix I J ℝ) (w : I→ℝ) (j : J) := white w (fun i=>A i j)
def nuisance (A : Matrix I J ℝ) (j : J) (w : I→ℝ) : Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ ((col A w) '' {k | k≠j})
def dualVec (A : Matrix I J ℝ) (j : J) (w : I→ℝ) : EuclideanSpace ℝ I :=
  ∑k, ((gram w A A)⁻¹ j k) • col A w k

omit [Fintype J] [DecidableEq J] in
theorem col_inner (A : Matrix I J ℝ) (k : J) {w : I→ℝ} (wp : ∀i,0<w i) (y : I→ℝ) :
    ⟪col A w k, white w y⟫_ℝ=rhs A w y k := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl;intro i _
  change (Real.sqrt (w i)*y i)*(Real.sqrt (w i)*A i k)=A i k*(w i*y i)
  calc _ = A i k * ((Real.sqrt (w i))^2*y i) := by ring
       _ = _ := by rw [Real.sq_sqrt (wp i).le]

theorem vec_score (A : Matrix I J ℝ) (j : J) {w : I→ℝ} (wp : ∀i,0<w i) (y : I→ℝ) :
    ⟪dualVec A j w, white w y⟫_ℝ=score A j w y := by
  rw [dualVec,sum_inner]
  apply sum_congr rfl;intro i _
  rw [real_inner_smul_left,col_inner A i wp]

theorem vec_col (A : Matrix I J ℝ) (j k : J) {w : I→ℝ} (wp : ∀i,0<w i)
    (full : ∃p : J→I,minorRows A p≠0) :
    ⟪dualVec A j w,col A w k⟫_ℝ=(1 : Matrix J J ℝ) j k := by
  rw [col,vec_score A j wp]
  let G := gram w A A
  have inv := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr (gramPos A full wp).ne')
  have eq := congrArg (fun q : Matrix J J ℝ=>q j k) inv
  exact eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem dual_direction (V : J→E) (j : J) (a : J→ℝ) (b : E)
    (rep : b=∑k,a k • V k) (lin : ∀ k,⟪b,V k⟫_ℝ=if j=k then 1 else 0) (Y : E) :
    let N := Submodule.span ℝ (V '' {k | k≠j})
    let P := Nᗮ.orthogonalProjection
    0≤⟪P (V j),P Y⟫_ℝ ↔ 0≤⟪b,Y⟫_ℝ := by
  classical
  let N := Submodule.span ℝ (V '' {k | k≠j})
  let P := Nᗮ.orthogonalProjection
  have bn : b∈Nᗮ := by
    have h : N≤LinearMap.ker ((innerSL ℝ b).toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      change ⟪b,V k⟫_ℝ=0
      rw [lin,if_neg (Ne.symm hk)]
    intro x hx
    exact (real_inner_comm b x).trans (show ⟪b,x⟫_ℝ=0 from h hx)
  have be : b≠0 := by
    intro h
    have t := lin j
    rw [h,inner_zero_left,if_pos rfl] at t
    exact zero_ne_one t
  have ea : ‖b‖^2=a j := by
    calc ‖b‖^2=⟪b,b⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
         _ = ∑k,a k*⟪b,V k⟫_ℝ := by
           conv_lhs => rhs; rw [rep]
           rw [inner_sum];simp only [real_inner_smul_right]
         _ = a j := by simp [lin]
  have ap : 0<a j := by rw [←ea];exact sq_pos_of_pos (norm_pos_iff.mpr be)
  have kill (k : J) (hk : k≠j) : P (V k)=0 := by
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span ⟨k,hk,rfl⟩
  have pb : P b=a j • P (V j) := by
    rw [rep,map_sum]
    simp only [map_smul]
    apply sum_eq_single j
    · intro k _ hk;rw [kill k hk,smul_zero]
    · simp
  have bb : P b=⟨b,bn⟩ := Nᗮ.orthogonalProjection_mem_subspace_eq_self ⟨b,bn⟩
  have eq : a j*⟪P (V j),P Y⟫_ℝ=⟪b,Y⟫_ℝ := by
    rw [←real_inner_smul_left,←pb,bb]
    exact Submodule.inner_orthogonalProjection_eq_of_mem_left Nᗮ ⟨b,bn⟩ Y
  dsimp only
  rw [←eq]
  exact (mul_nonneg_iff_of_pos_left ap).symm

theorem proj_score_sign (A : Matrix I J ℝ) (j : J) {w : I→ℝ} (wp : ∀i,0<w i)
    (full : ∃p : J→I,minorRows A p≠0) (y : I→ℝ) :
    let P := (nuisance A j w)ᗮ.orthogonalProjection
    0≤⟪P (col A w j),P (white w y)⟫_ℝ ↔ 0≤score A j w y := by
  let b := dualVec A j w
  have lin (k:J) : ⟪b,col A w k⟫_ℝ=if j=k then 1 else 0 := by
    simpa only [Matrix.one_apply] using (vec_col A j k wp full)
  have d := dual_direction (col A w) j ((gram w A A)⁻¹ j) b rfl lin (white w y)
  rw [vec_score A j wp] at d
  exact d

/-- Universal physical cone test. The generator set contains every observed
difference, including arbitrarily many remote competitors. -/
theorem cone_iff {𝒳 : Type*} (A : Matrix I J ℝ) (j : J) (Y : 𝒳→I→ℝ) (K : Set 𝒳)
    (full : ∃p : J→I,minorRows A p≠0) :
    (∀w : I→ℝ,(∀i,0<w i) →
       infDist (-(col A w j)) (MeasuredCone.closedCone (((nuisance A j w) : Set _) ∪ (white w ∘ Y) '' K))
          = ‖(nuisance A j w)ᗮ.orthogonalProjection (col A w j)‖) ↔
    (∀p : J→I,minorRows A p≠0 → ∀x∈K,0≤subScore A j p (Y x)) := by
  rw [←allObservations A j Y K full]
  apply forall_congr';intro w
  apply forall_congr';intro wp
  refine (ClusterJetCriterion.iff_generators (nuisance A j w) ((white w ∘ Y) '' K) (col A w j)).trans ?_
  simp only [forall_mem_image,Function.comp_apply]
  exact forall_congr' fun x=>forall_congr' fun _=>proj_score_sign A j wp full (Y x)

end ClusterDiagonalGeometry

