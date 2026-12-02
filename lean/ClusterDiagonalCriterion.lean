import ClusterDiagonalMinors

/-! Full arbitrary positive precision versus all nonsingular subgrid barycentric
tests. The full measured potential is the indicated coordinate of the genuine
weighted Gram inverse. The subgrid potentials use their actual inverse matrices. -/
open Finset Matrix
open scoped BigOperators
noncomputable section
namespace ClusterDiagonalCriterion
open ClusterDiagonalMinors EndpointBinet
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def rhs (A : Matrix I J ℝ) (w y : I→ℝ) := A.transpose.mulVec (fun i=>w i*y i)
def score (A : Matrix I J ℝ) (j : J) (w y : I→ℝ) := ((gram w A A)⁻¹.mulVec (rhs A w y)) j

def subScore (A : Matrix I J ℝ) (j : J) (p : J→I) (y : I→ℝ) :=
  ((A.submatrix p id)⁻¹.mulVec (fun i=>y (p i))) j

omit [Fintype J] in
theorem gramReplace (A : Matrix I J ℝ) (j : J) (w y : I→ℝ) :
    gram w A (A.updateCol j y)=(gram w A A).updateCol j (rhs A w y) := by
  ext i k
  by_cases s : k=j
  · subst k; simp [gram,rows,rhs,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  · simp [gram,rows,rhs,Matrix.mul_apply,Matrix.updateCol_ne s]

omit [Fintype I] [Fintype J] in
theorem subReplace (A : Matrix I J ℝ) (j : J) (p : J→I) (y : I→ℝ) :
    (A.updateCol j y).submatrix p id=(A.submatrix p id).updateCol j (fun i=>y (p i)) := by
  ext i k
  by_cases s : k=j
  · subst k;simp
  · simp [Matrix.updateCol_ne s]

omit [Fintype I] in
theorem cramer (A : Matrix J J ℝ) (j : J) (y : J→ℝ) (an : A.det≠0) :
    A.det*(A⁻¹.mulVec y) j=(A.updateCol j y).det := by
  have id := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A y (isUnit_iff_ne_zero.mpr an)) j
  simpa only [Matrix.smul_mulVec_assoc,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply] using id

omit [Fintype I] in
theorem local_sign (A : Matrix I J ℝ) (j : J) (y : I→ℝ)
    (p : J→I) (np : minorRows A p≠0) :
    0≤minorRows A p*minorRows (A.updateCol j y) p ↔ 0≤subScore A j p y := by
  have id := cramer (A.submatrix p id) j (fun i=>y (p i)) np
  have eq : minorRows (A.updateCol j y) p=minorRows A p*subScore A j p y :=
    (congrArg Matrix.det (subReplace A j p y)).trans id.symm
  rw [eq,←mul_assoc]
  exact (mul_nonneg_iff_of_pos_left (mul_self_pos.mpr np))

/-- Direct numerical-test statement. No positivity of subgrid determinants is
required. Singular and repeated-row selections contribute zero to the full
Cauchy--Binet sum. -/
theorem potential_iff (A : Matrix I J ℝ) (j : J) (y : I→ℝ) (full : ∃p : J→I,minorRows A p≠0) :
    (∀w : I→ℝ,(∀i,0<w i) → 0≤score A j w y) ↔
    (∀p : J→I,minorRows A p≠0 → 0≤subScore A j p y) := by
  have sign (w : I→ℝ) (wp : ∀i,0<w i) :
      0≤(gram w A (A.updateCol j y)).det ↔ 0≤score A j w y := by
    have pos := gramPos A full wp
    rw [gramReplace,←cramer _ _ _ pos.ne']
    exact mul_nonneg_iff_of_pos_left pos
  constructor
  · intro all p nz
    apply (local_sign A j y p nz).mp
    apply (mixed_positive_iff A (A.updateCol j y)).mp _ p nz
    exact fun w wp=>(sign w wp).mpr (all w wp)
  · intro all w wp
    apply (sign w wp).mp
    apply (mixed_positive_iff A (A.updateCol j y)).mpr _ w wp
    exact fun p nz=>(local_sign A j y p nz).mpr (all p nz)

theorem allObservations {𝒳 : Type*} (A : Matrix I J ℝ) (j : J) (Y : 𝒳→I→ℝ) (K : Set 𝒳)
    (full : ∃p : J→I,minorRows A p≠0) :
    (∀w : I→ℝ,(∀i,0<w i) → ∀x∈K,0≤score A j w (Y x)) ↔
    (∀p : J→I,minorRows A p≠0 → ∀x∈K,0≤subScore A j p (Y x)) := by
  constructor
  · intro h p pn x hx
    exact (potential_iff A j (Y x) full).mp (fun w wp=>h w wp x hx) p pn
  · intro h w wp x hx
    exact (potential_iff A j (Y x) full).mpr (fun p pn=>h p pn x hx) w wp

end ClusterDiagonalCriterion