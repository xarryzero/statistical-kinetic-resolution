import ClusterDiagonalCriterion
import Mathlib.Algebra.BigOperators.Field
open Finset Matrix
open scoped BigOperators
noncomputable section
namespace ClusterDiagonalAverage
open ClusterDiagonalMinors ClusterDiagonalCriterion EndpointBinet
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def weight (A : Matrix I J ℝ) (w : I→ℝ) (p : J→I) : ℝ :=
  (∏k,w (p k))*(minorRows A p)^2

theorem total (A : Matrix I J ℝ) (w : I→ℝ) :
    (∑p : J→I,weight A w p) = (Fintype.card (Equiv.Perm J):ℝ)*(gram w A A).det := by
  simpa only [weight,pow_two] using (weightedBinet w A A).symm

theorem total_pos (A : Matrix I J ℝ) {w : I→ℝ} (wp : ∀i,0<w i)
    (full : ∃p : J→I,minorRows A p≠0) : 0 < ∑p : J→I,weight A w p := by
  rw [total];exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (gramPos A full wp)

/-- Exact convex mixing weights, including the permutations of each row set
and zero weight on singular row choices. -/
theorem sum_score (A : Matrix I J ℝ) (j : J) {w : I→ℝ} (wp : ∀i,0<w i)
    (full : ∃p : J→I,minorRows A p≠0) (y : I→ℝ) :
    score A j w y = ∑p : J→I, (weight A w p/(∑q : J→I,weight A w q))*subScore A j p y := by
  let T := ∑q : J→I,weight A w q
  have tn : T≠0 := (total_pos A wp full).ne'
  have id (p : J→I) : minorRows A p*minorRows (A.updateCol j y) p =
      (minorRows A p)^2*subScore A j p y := by
    by_cases hp : minorRows A p=0
    · simp [hp]
    · have h := cramer (A.submatrix p id) j (fun k=>y (p k)) hp
      have eq : minorRows (A.updateCol j y) p=minorRows A p*subScore A j p y :=
        (congrArg Matrix.det (subReplace A j p y)).trans h.symm
      rw [eq];ring
  have h := weightedBinet w A (A.updateCol j y)
  rw [gramReplace,←cramer _ _ _ (gramPos A full wp).ne',←mul_assoc,←total] at h
  have avg : T*score A j w y = ∑p : J→I,weight A w p*subScore A j p y := by
    refine h.trans (sum_congr rfl (fun p _=>?_))
    rw [id,weight,mul_assoc]
  have mul (p : J→I) : weight A w p/T*subScore A j p y=(weight A w p*subScore A j p y)/T := by ring
  change _=∑p,weight A w p/T*subScore A j p y
  simp only [mul,←sum_div]
  exact (eq_div_iff tn).mpr ((mul_comm ..).trans avg)

end ClusterDiagonalAverage
