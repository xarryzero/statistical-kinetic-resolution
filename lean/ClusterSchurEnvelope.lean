import ClusterSchurInverse
import EndpointBoundary
open Set
open scoped InnerProductSpace
noncomputable section
namespace ClusterSchurEnvelope
open ClusterSchurInverse QuotientMetric ConeBudget BudgetDistortion

variable {L F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def rawCost {l u : ℝ} (d : Data L F l u) (v : F) :=
  sInf (Set.range (fun x:L=>raw d.A d.C d.D x v))

def rawRatios (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] (l u : ℝ)
    (v : F) (S : Set F) : Set ℝ :=
  {z | ∃d : Data L F l u, ∃w∈S, ∃r : ℝ, 0≤r ∧ z=rawCost d (v+r • w)/rawCost d v}

variable [FiniteDimensional ℝ L]

theorem ratios {l u : ℝ} (lp : 0<l) (lu : l≤u) (v : F) (S : Set F) :
    rawRatios L l u v S=possible l u v S := by
  ext z
  constructor
  · rintro ⟨d,w,wm,r,rp,rfl⟩
    refine ⟨d.G lp,d.gramBounds lp,w,wm,r,rp,?_⟩
    exact congrArg₂ (·/·) (d.minimum lp _).csInf_eq (d.minimum lp _).csInf_eq
  · rintro ⟨G,hg,w,wm,r,rp,rfl⟩
    have mem : G∈attainableSchurs L F l u lp := by rw [schur_range L F lp lu];exact hg
    obtain ⟨A,C,D,J,bd,ha,hd,hj,ge⟩ := mem
    let d : Data L F l u := ⟨A,C,D,J,bd,ha,hd,hj⟩
    change G=d.G lp at ge
    subst G
    refine ⟨d,w,wm,r,rp,?_⟩
    exact congrArg₂ (·/·) (d.minimum lp _).csInf_eq.symm (d.minimum lp _).csInf_eq.symm

/-- Sharp ratio in raw precision blocks with both nuisance minimizations in
the statement. The aperture belongs to the actual retained positive cone. -/
theorem raw_sharp (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {l u c : ℝ} (lp : 0<l) (lu : l≤u) (cn : 0≤c)
    (v : F) (vn : ‖v‖=1) (S : Set F) (un : ∀w∈S,‖w‖=1)
    (angle : ∀w∈S,c≤⟪v,w⟫_ℝ) (hit : ∃w∈S,⟪v,w⟫_ℝ=c) :
    IsLeast (rawRatios L l u v {w | w∈closure {x | PositiveSpan S x} ∧ ‖w‖=1}) (worstSq l u c) := by
  rw [ratios lp lu]
  apply sharp_closed_cone lp lu cn v vn S
  · intro w hw;simpa only [un w hw,mul_one] using angle w hw
  · obtain ⟨w,wm,wh⟩:=hit;exact ⟨w,wm,un w wm,wh⟩

/-- The reciprocal is an actual maximum for the same primitive full-block
class, with the same attaining block precision and contact. -/
theorem reciprocal {l u c : ℝ} (lp : 0<l) (lu : l≤u) (cn : 0≤c) (c1 : c≤1)
    (v : F) (S : Set F) (best : IsLeast (possible l u v S) (worstSq l u c)) :
    IsGreatest ((fun x:ℝ=>x⁻¹) '' rawRatios L l u v S) ((worstSq l u c)⁻¹) := by
  rw [ratios lp lu]
  refine ⟨⟨_,best.1,rfl⟩,?_⟩
  rintro _ ⟨a,am,rfl⟩
  exact inv_anti₀ (positive_floor lp lu cn c1) (best.2 am)

end ClusterSchurEnvelope
