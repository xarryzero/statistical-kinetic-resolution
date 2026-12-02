import ClusterCertificate
import Mathlib.Algebra.BigOperators.Field
open Finset Polynomial Set
open scoped BigOperators
noncomputable section
namespace ClusterScalarAllocation

def money {I : Type*} [Fintype I] (p y : I→ℝ) := ∑i,p i*(y i)^2
def axis (x : ℝ) : ℝ := if 0<x then 1 else -1

theorem signs {x : ℝ} (nz : x≠0) : x*axis x=|x| ∧ |x| *axis x=x ∧ (axis x)^2=1 := by
  rcases lt_or_gt_of_ne nz with hn|hp
  · simp [axis,abs_of_neg hn,not_lt.mpr hn.le]
  · simp [axis,abs_of_pos hp,hp]

/-- Exact minimax allocation on an invertible square support, seen as its
coefficient-extraction hyperplane. The proof gives an optimal primal residual
and an optimal design even when competing designs permit zero allocations. -/
theorem plane {I : Type*} [Fintype I] [Nonempty I] (a : I→ℝ) (nz : ∀i,a i≠0) :
    let T := ∑i,|a i|
    let p := fun i=>|a i|/T
    let z := fun i=>axis (a i)/T
    0<T ∧ (∀i,0<p i) ∧ ∑i,p i=1 ∧ ∑i,a i*z i=1 ∧
      (∀y : I→ℝ,(∑i,a i*y i)=1 → T⁻¹^2≤money p y) ∧
      (∀q : I→ℝ,(∑i,q i)=1 → money q z=T⁻¹^2) := by
  classical
  let T := ∑i,|a i|
  let p := fun i=>|a i|/T
  let z := fun i=>axis (a i)/T
  have tp : 0<T := sum_pos (fun i _=>abs_pos.mpr (nz i)) univ_nonempty
  have pp (i) : 0<p i := div_pos (abs_pos.mpr (nz i)) tp
  have ps : ∑i,p i=1 := by simp only [p,←sum_div,T,div_self (ne_of_gt tp)]
  have sq (i) : (z i)^2=T⁻¹^2 := by simp [z,div_pow,(signs (nz i)).2.2]
  have prod (i) : a i*z i=|a i|/T := by rw [show a i*z i=(a i*axis (a i))/T by dsimp [z];ring,(signs (nz i)).1]
  have za : ∑i,a i*z i=1 := by simpa only [prod] using ps
  have cross (i) : p i*z i=a i*T⁻¹^2 := by
    calc _=(|a i| *axis (a i))*T⁻¹^2 := by dsimp [p,z];ring
         _ = _ := by rw [(signs (nz i)).2.1]
  have zq (q : I→ℝ) (m : (∑i,q i)=1) : money q z=T⁻¹^2 := by
    simp only [money,sq,←sum_mul,m,one_mul]
  refine ⟨tp,pp,ps,za,?_,zq⟩
  intro y eq
  have ex : (∑i,(p i*z i)*y i)=T⁻¹^2 := by
    simp only [cross]
    calc _ = (∑i,a i*y i)*T⁻¹^2 := by rw [sum_mul];apply sum_congr rfl;intro i _;ring
         _ = _ := by rw [eq,one_mul]
  have non : 0≤∑i,p i*(y i-z i)^2 := sum_nonneg (fun i _=>mul_nonneg (pp i).le (sq_nonneg _))
  have id : (∑i,p i*(y i-z i)^2)=money p y-2*(∑i,p i*z i*y i)+money p z := by
    simp only [money,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [id,ex,zq p ps] at non
  linarith

def extractor {m : ℕ} (t h : Fin (m+1)→ℝ) (i : Fin (m+1)) :=
  (h i*ClusterCardinal.slope t i)⁻¹
def interpolate {m : ℕ} (t h y : Fin (m+1)→ℝ) :=
  Lagrange.interpolate univ t (fun i=>y i/h i)

theorem leading {m : ℕ} (t h y : Fin (m+1)→ℝ) :
    (interpolate t h y).coeff m = ∑i,extractor t h i*y i := by
  classical
  rw [interpolate,Lagrange.interpolate_apply,finset_sum_coeff]
  apply sum_congr rfl;intro i _
  have he : Lagrange.basis univ t i=C (ClusterCardinal.slope t i)⁻¹*ClusterGram.R t i := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,ClusterGram.R,ClusterGram.factors,ClusterCardinal.slope,
      prod_mul_distrib,←map_prod,Finset.prod_inv_distrib]
  have d : (ClusterGram.R t i).natDegree=m := by
    change (Lagrange.nodal (univ.erase i) t).natDegree=_
    simp [Lagrange.natDegree_nodal,card_erase_of_mem]
  have mon : (ClusterGram.R t i).Monic := Lagrange.nodal_monic
  have c : (ClusterGram.R t i).coeff m=1 := (congrArg (ClusterGram.R t i).coeff d).symm.trans ((coeff_natDegree ..).trans mon)
  rw [he,coeff_C_mul,coeff_C_mul,c]
  simp [extractor,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

def admissible (m : ℕ) (P : ℝ[X]) := P.degree < ((m+1 : ℕ):WithBot ℕ) ∧ P.coeff m=1

theorem contrast {m : ℕ} (t h : Fin (m+1)→ℝ) (ht : Function.Injective t) (hh : ∀i,h i≠0) (P : ℝ[X])
    (adm : admissible m P) : (∑i,extractor t h i*(h i*P.eval (t i)))=1 := by
  have eq : interpolate t h (fun i=>h i*P.eval (t i))=P := by
    unfold interpolate
    simp only [mul_div_cancel_left₀ _ (hh _)]
    exact (Lagrange.eq_interpolate ht.injOn (by simpa using adm.1)).symm
  rw [←leading,eq];exact adm.2

theorem realize {m : ℕ} (t h y : Fin (m+1)→ℝ) (ht : Function.Injective t) (hh : ∀i,h i≠0)
    (e : (∑i,extractor t h i*y i)=1) : admissible m (interpolate t h y) ∧
      ∀i,h i*(interpolate t h y).eval (t i)=y i := by
  refine ⟨⟨?_,(leading t h y).trans e⟩,?_⟩
  · simpa [interpolate] using Lagrange.degree_interpolate_lt (s:=univ) (fun i=>y i/h i) ht.injOn
  · intro i
    rw [interpolate,Lagrange.eval_interpolate_at_node _ ht.injOn (mem_univ i)]
    field_simp [hh i]

def weightedValues {I : Type*} [Fintype I] (m : ℕ) (t h p : I→ℝ) : Set ℝ :=
  {v | ∃ P : ℝ[X], admissible m P ∧ v=money p (fun i=>h i*P.eval (t i))}

/-- Cost per independent scalar reading on M distinct physical times.
The signed extractor is exactly the reciprocal of h_i Q'(t_i).
Its absolute value normalized over the sites is the sharp allocation. -/
theorem saturated {m : ℕ} (t h : Fin (m+1)→ℝ) (ht : Function.Injective t) (hh : ∀i,0<h i) :
    let a := extractor t h
    let T := ∑i,|a i|
    let p := fun i=>|a i|/T
    0<T ∧ (∀i,0<p i) ∧ ∑i,p i=1 ∧ IsLeast (weightedValues m t h p) (T⁻¹^2) ∧
      ∀q : Fin (m+1)→ℝ,(∑i,q i)=1 → T⁻¹^2∈weightedValues m t h q := by
  let a := extractor t h
  let T := ∑i,|a i|
  let p := fun i=>|a i|/T
  let z := fun i=>axis (a i)/T
  have nz (i) : a i≠0 := inv_ne_zero (mul_ne_zero (hh i).ne' (ClusterCardinal.slope_ne_zero ht i))
  obtain ⟨tp,pp,ps,ad,lb,exactZ⟩ := plane a nz
  obtain ⟨az,v⟩:=realize t h z ht (fun i=>(hh i).ne') ad
  have vv : (fun i=>h i*(interpolate t h z).eval (t i))=z := funext v
  have k (q : Fin (m+1)→ℝ) (qs : ∑i,q i=1) : T⁻¹^2∈weightedValues m t h q := by
    exact ⟨interpolate t h z,az,by rw [vv];exact (exactZ q qs).symm⟩
  refine ⟨tp,pp,ps,⟨k p ps,?_⟩,k⟩
  rintro v' ⟨P,adm,rfl⟩
  exact lb _ (contrast t h ht (fun i=>(hh i).ne') _ adm)

end ClusterScalarAllocation
