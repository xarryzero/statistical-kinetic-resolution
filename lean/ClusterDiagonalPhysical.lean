import ClusterDiagonalGeometry
import ClusterDiagonalAverage
open Finset Matrix Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace ClusterDiagonalPhysical
open ClusterDiagonalMinors ClusterDiagonalCriterion ClusterDiagonalGeometry EndpointBinet
variable {I : Type*} [Fintype I]

def jets (m : ℕ) (J : ℕ→I→ℝ) : Matrix I (Fin (m+1)) ℝ := fun i j=> J (j.val+1) i

theorem low (m : ℕ) (J : ℕ→I→ℝ) (w : I→ℝ) :
    nuisance (jets m J) (Fin.last m) w=PhysicalCollision.nuisance (m+1) (fun k=>white w (J k)) := by
  apply congrArg (Submodule.span ℝ)
  ext v
  constructor
  · rintro ⟨k,hk,rfl⟩
    have ne : k≠Fin.last m := hk
    have lt : k.val<m := by
      by_contra! ge
      exact ne (Fin.ext (by simp only [Fin.val_last]; omega))
    exact ⟨k.val+1,by omega,by omega,rfl⟩
  · rintro ⟨k,hk,hk',rfl⟩
    let i : Fin (m+1) := ⟨k-1,by omega⟩
    refine ⟨i,?_,?_⟩
    · intro e
      have v := congrArg Fin.val e
      change k-1=m at v
      omega
    · change white w (J ((k-1)+1))=white w (J k)
      rw [show k-1+1=k by omega]

theorem rawDiff (w x y : I→ℝ) : white w (x-y)=white w x-white w y := by
  ext i
  change Real.sqrt (w i)*(x i-y i)=Real.sqrt (w i)*x i-Real.sqrt (w i)*y i
  ring

/-- Exact physical local/global criterion in the very same gamma used in
the sharp distance and mass theorems. J is the supplied raw jet table
and f is the actual measured curve before diagonal whitening. -/
theorem physical {m : ℕ} (J : ℕ→I→ℝ) (f : ℝ→I→ℝ) (K : Set ℝ) (c : ℝ)
    (full : ∃p : Fin (m+1)→I,minorRows (jets m J) p≠0) :
    (∀w : I→ℝ,(∀i,0<w i) →
       let B := fun k=>white w (J k)
       PhysicalCollision.gamma (m+1) B K (fun x=>white w (f x)) c =
           ‖(PhysicalCollision.nuisance (m+1) B)ᗮ.orthogonalProjection (B (m+1))‖) ↔
    (∀p : Fin (m+1)→I,minorRows (jets m J) p≠0 → ∀x∈K,0≤subScore (jets m J) (Fin.last m) p (f x-f c)) := by
  refine Iff.trans ?_ (cone_iff (jets m J) (Fin.last m) (fun x=>f x-f c) K full)
  apply forall_congr';intro w
  apply forall_congr';intro _
  have eq : white w ∘ (fun x=>f x-f c) = fun x=>white w (f x)-white w (f c) := by
    funext k;exact rawDiff w _ _
  rw [low,eq]
  change PhysicalCollision.gamma _ _ _ _ _=_ ↔ _
  rfl

end ClusterDiagonalPhysical
