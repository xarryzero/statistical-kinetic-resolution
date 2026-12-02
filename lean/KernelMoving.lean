import ClusterLocalHermite
import ClusterMoving
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Set Finset Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace KernelMoving

def jet {M} (f : Fin (M+1)→ℕ→ℝ→ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j=>f j i.val 0/i.val.factorial

def mat {M} (f : Fin (M+1)→ℕ→ℝ→ℝ) (q : Fin (M+1)→ℝ[X]) :
    Matrix (Fin (M+1)) (Fin (M+1)) ℝ := fun i j=>if i.val=M then jet f i j else (q j).coeff i.val

def sumF {n} (f : Fin n→ℕ→ℝ→ℝ) (b : Fin n → ℝ) (m : ℕ) (x : ℝ) := ∑ j,b j*f j m x
def chain (M : ℕ) (f : ℕ→ℝ→ℝ) (R : ℝ) := ∀ j<M,∀ x∈Icc (-R) R,HasDerivAt (f j) (f (j+1) x) x

theorem stability {n} (A : Matrix (Fin n) (Fin n) ℝ) (ha : IsUnit A.det) :
    ∃ L : ℝ, 0<L ∧ ∀ x, ‖x‖≤L*‖A.mulVec x‖ := by
  let B:=A⁻¹
  let K:=1+∑ i,∑ j, |B i j|
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨1+n*K,by positivity,?_⟩
  intro x
  have e (i j : Fin n) : |B i j-(0:Matrix _ _ ℝ) i j|≤K := by
    change |B i j-0|≤K; rw [sub_zero]
    have h := single_le_sum (s:=univ) (f:=fun j' => |B i j'|) (fun _ _=>abs_nonneg _) (mem_univ j)
    have h' := single_le_sum (s:=univ) (f:=fun i'=>∑ j',|B i' j'|) (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_univ i)
    dsimp only [K]; linarith
  have hh:=ClusterCardinal.matrix_perturb B 0 hK.le e (A.mulVec x)
  rw [Matrix.zero_mulVec,sub_zero,Matrix.mulVec_mulVec,show B*A=1 from A.nonsing_inv_mul ha,Matrix.one_mulVec] at hh
  linarith [norm_nonneg (A.mulVec x)]

theorem scalar_column {r} (hr : 0<r) (f : ℕ→ℝ→ℝ) (R B H : ℝ)
    (der : chain (2*r) f R) (hb : 0≤B) (hbound : ∀ x∈Icc (-R) R,|f (2*r) x|≤B)
    (hp : 0<H) (hs : H≤R) (h1 : 2*H≤1) (V : Finset ℝ) (vc : V.card=r) (hv : ∀y∈V, |y|≤H) :
    ∃ q : ℝ[X], q.natDegree<2*r ∧ (∀y∈V,q.eval y=f 0 y) ∧
       (∀y∈V,q.derivative.eval y=f 1 y) ∧ ∀m<2*r, |q.coeff m-f m 0/m.factorial|≤2*B*H := by
  obtain ⟨q,deg,val,dval⟩:=ClusterCardinal.exists_hermite_interpolant hr V vc (f 0) (f 1)
  refine ⟨q,deg,val,dval,?_⟩
  have sub : Icc (-H) H⊆Icc (-R) R := Icc_subset_Icc (neg_le_neg hs) hs
  intro m hm
  have hh := ClusterLocalHermite.hermite_coeff_bound hr f (fun j hj y hy=>der j hj y (sub hy)) V vc hp.le hb hv
    (fun y hy=>hbound y (sub hy)) q deg (fun y h=>(val y h).symm) (fun y h=>(dval y h).symm) m hm
  have fm : 1≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have pw:=pow_le_of_le_one (show 0≤2*H by positivity) h1 (show 2*r-m≠0 by omega)
  exact hh.trans ((div_le_self (by positivity) fm).trans (by nlinarith only [mul_le_mul_of_nonneg_right pw hb]))

/-- Uniform movement of double zeros with raw C^(2r) jet data on a neighbourhood.
The fixed top jet is preserved exactly. All interpolation constants are gap-free. -/
theorem move {r} (hr : 0<r) (f : Fin (2*r+1)→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (R B : ℝ)
    (Rp : 0<R) (Bp : 0<B) (di : ∀j,chain (2*r) (f j) R) (dg : chain (2*r) g R)
    (fb : ∀ j y,y∈Icc (-R) R → |f j (2*r) y|≤B) (gb : ∀ y∈Icc (-R) R,|g (2*r) y|≤B)
    (hi : IsUnit (jet f).det) (zeros : ∀m<2*r,g m 0=0) :
    ∃ K h : ℝ, 0<K ∧ 0<h ∧ ∀ H : ℝ,0<H → H≤h → ∀ V : Finset ℝ,V.card=r → (∀y∈V,|y|≤H) →
      ∃ b : Fin (2*r+1)→ℝ, ‖b‖≤K*H ∧
        (∀y∈V,g 0 y+sumF f b 0 y=0) ∧ (∀y∈V,g 1 y+sumF f b 1 y=0) ∧ sumF f b (2*r) 0=0 := by
  classical
  obtain ⟨L,hL,linv⟩:=stability (jet f) hi
  let N:ℝ:=((2*r+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have pp : 0<4*L*N*B := by positivity
  refine ⟨4*L*B,min R (min (1/2) (1/(4*L*N*B))),by positivity,lt_min Rp (lt_min (by norm_num) (one_div_pos.mpr pp)),?_⟩
  intro H hH hh V vc hv
  have hs:=hh.trans (min_le_left _ _)
  have h1 : 2*H≤1 := by linarith [hh.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hsmall: H*(4*L*N*B)≤1 := (le_div_iff₀ pp).mp (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  choose q dq qv qd qe using fun j=>scalar_column hr (f j) R B H (di j) Bp.le (fb j) hH hs h1 V vc hv
  obtain ⟨Q,dQ,Qv,Qd,Qe⟩ := scalar_column hr g R B H dg Bp.le gb hH hs h1 V vc hv
  let rhs (i : Fin (2*r+1)) := if i.val=2*r then 0 else -Q.coeff i.val
  have rb : ‖rhs‖≤2*B*H := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro i
    simp only [rhs,Real.norm_eq_abs]; split
    · simp [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Bp.le) hH.le]
    · have hm : i.val<2*r := by have h:=i.isLt; omega
      simpa [zeros i.val hm] using Qe i.val hm
  have entry (i j : Fin (2*r+1)) : |jet f i j-mat f q i j|≤2*B*H := by
    by_cases h : i.val=2*r
    · simp [mat,h,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Bp.le) hH.le]
    · rw [mat,if_neg h,abs_sub_comm]; exact qe j i.val (by have hh:=i.isLt; omega)
  obtain ⟨b,eqn,bb⟩:=ClusterMoving.smallInverse (jet f).mulVecLin (mat f q).mulVecLin hL.le
    (e:=N*(2*B*H)) (by linarith only [hsmall]) linv (fun c=>ClusterCardinal.matrix_perturb _ _
      (by positivity : 0≤2*B*H) entry c) rhs
  let out:=∑ j,C (b j)*q j
  have poly : out= -Q := by
    ext m; by_cases hm : m<2*r
    · let i : Fin (2*r+1) := ⟨m,by omega⟩
      have row:=congrFun eqn i
      simpa [out,finset_sum_coeff,coeff_C_mul,Matrix.mulVec,dotProduct,mat,rhs,i,hm.ne,show m≠r*2 by omega,mul_comm] using row
    · simp [out,finset_sum_coeff,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (dQ.trans_le (le_of_not_gt hm)),
        fun j=>coeff_eq_zero_of_natDegree_lt ((dq j).trans_le (le_of_not_gt hm))]
  refine ⟨b,bb.trans (by linarith only [mul_le_mul_of_nonneg_left rb (show 0≤2*L by positivity)]),?_,?_,?_⟩
  · intro y hy; have e:=congrArg (Polynomial.eval y) poly
    have sv : sumF f b 0 y= -g 0 y := by simpa [out,sumF,eval_finset_sum,fun j=>qv j y hy,Qv y hy] using e
    linarith
  · intro y hy; have e:=congrArg (fun p : ℝ[X]=>p.derivative.eval y) poly
    have sv : sumF f b 1 y= -g 1 y := by
      simpa [out,sumF,eval_finset_sum,derivative_sum,derivative_mul,fun j=>qd j y hy,Qd y hy] using e
    linarith
  · have last:=congrFun eqn (Fin.last (2*r))
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,mat,Fin.val_last,if_true,jet,
      div_mul_eq_mul_div,←sum_div,rhs] at last
    have ff : ((2*r).factorial:ℝ)≠0 := by positivity
    simpa [sumF,mul_comm] using (div_eq_iff ff).mp last
end KernelMoving