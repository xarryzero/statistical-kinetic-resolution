import ClusterScalarAllocation
open Finset Polynomial Set
open scoped BigOperators
noncomputable section
namespace ClusterScalarMenu
open ClusterScalarAllocation
variable {I : Type*} [Fintype I] [DecidableEq I]

def allocate {m : ℕ} (pick : Fin (m+1)→I) (p : Fin (m+1)→ℝ) (i : I) : ℝ :=
  ∑j,if i=pick j then p j else 0

theorem allocated_sum {m : ℕ} (pick : Fin (m+1)→I) (p : Fin (m+1)→ℝ) (f : I→ℝ) :
    (∑i,allocate pick p i*f i) = ∑j,p j*f (pick j) := by
  simp only [allocate,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  simp [ite_mul]

def fit {m : ℕ} (t h : Fin (m+1)→ℝ) :=
  let a := extractor t h
  interpolate t h (fun i=>axis (a i)/(∑j,|a j|))

/-- A directly checkable certificate on an arbitrary physical sampling menu.
It evaluates a single explicit interpolating polynomial at every offered time.
Every competing budget is dominated when these scalar inequalities hold. -/
theorem certifiedOptimal {m : ℕ} (t h : I→ℝ) (pick : Fin (m+1)→I)
    (inj : Function.Injective (t ∘ pick)) (hp : ∀i,0<h i)
    (off : ∀i,|h i*(fit (t ∘ pick) (h ∘ pick)).eval (t i)| ≤
      (∑j,|extractor (t ∘ pick) (h ∘ pick) j|)⁻¹) :
    let a := extractor (t ∘ pick) (h ∘ pick)
    let T := ∑j,|a j|
    let p := allocate pick (fun j=>|a j|/T)
    (∀i,0≤p i) ∧ (∑i,p i)=1 ∧
    IsLeast (weightedValues m t h p) (T⁻¹^2) ∧
    (∀q : I→ℝ,(∀i,0≤q i) → (∑i,q i)=1 → sInf (weightedValues m t h q) ≤ T⁻¹^2) := by
  let a := extractor (t ∘ pick) (h ∘ pick)
  let T := ∑j,|a j|
  let alloc := fun j=>|a j|/T
  let p := allocate pick alloc
  let z := fun j=>axis (a j)/T
  let Q := fit (t ∘ pick) (h ∘ pick)
  have nz (i) : a i≠0 := inv_ne_zero (mul_ne_zero (hp _).ne' (ClusterCardinal.slope_ne_zero inj i))
  obtain ⟨tp,pp,ps,ad,_,_⟩ := plane a nz
  obtain ⟨qa,qv⟩ := realize (t ∘ pick) (h ∘ pick) z inj (fun i=>(hp _).ne') ad
  obtain ⟨_,_,_,exactP,_⟩ := saturated (t ∘ pick) (h ∘ pick) inj (fun i=>hp _)
  have mass : (∑i,p i)=1 := by
    simpa only [mul_one] using (allocated_sum pick alloc (fun _=>1)).trans (by simpa only [mul_one] using ps)
  have sets : weightedValues m t h p=weightedValues m (t ∘ pick) (h ∘ pick) alloc := by
    ext v
    have e (P : ℝ[X]) : money p (fun i=>h i*P.eval (t i))=
        money alloc (fun i=>(h ∘ pick) i*P.eval ((t ∘ pick) i)) :=
      allocated_sum pick alloc _
    constructor
    · rintro ⟨P,ha,rfl⟩;exact ⟨P,ha,e P⟩
    · rintro ⟨P,ha,rfl⟩;exact ⟨P,ha,(e P).symm⟩
  refine ⟨?_,mass,sets ▸ exactP,?_⟩
  · intro i
    exact sum_nonneg (fun j _=>ite_nonneg (pp j).le le_rfl)
  · intro q qn qs
    let F := weightedValues m t h q
    have bound : BddBelow F := by
      refine ⟨0,?_⟩
      rintro v ⟨P,_,rfl⟩;exact sum_nonneg (fun i _=>mul_nonneg (qn _) (sq_nonneg _))
    have mem : money q (fun i=>h i*Q.eval (t i))∈F := ⟨Q,qa,rfl⟩
    refine (csInf_le bound mem).trans ?_
    calc _ ≤ ∑i,q i*T⁻¹^2 := by
           apply sum_le_sum;intro i _
           apply mul_le_mul_of_nonneg_left _ (qn _)
           exact sq_le_sq' (abs_le.mp (off i)).1 (abs_le.mp (off i)).2
         _ = _ := by rw [←sum_mul,qs,one_mul]

end ClusterScalarMenu
