import EndpointPhysical
import EndpointWitness
open scoped BigOperators InnerProductSpace Topology
open EndpointProjection EndpointSubgrid EndpointPhysical EndpointAperture EndpointAnchored EndpointWitness EndpointCompact
noncomputable section
namespace EndpointRaw
def rawValue (m : ℕ) (t u : ℝ) := if u=1 then a t (m+1) else response t u
def scale (m : ℕ) (u : ℝ) :=
  if u=0 ∨ u=1 then 1 else (1-cut u)+cut u/(Real.log u)^(m+1)
def shift (m : ℕ) (u : ℝ) (j : Fin m) :=
  if u=0 ∨ u=1 then 0 else -cut u/(Real.log u)^(m+1)*(Real.log u)^(j.val+1)

theorem scale_pos {m : ℕ} (hm : Even (m+1)) {u : ℝ} (hu : 0≤u) : 0<scale m u := by
  unfold scale
  split_ifs with hi
  · norm_num
  · have hp : 0<u := lt_of_le_of_ne hu (fun e => hi (Or.inl e.symm))
    have hn : Real.log u≠0 := fun e => hi (Or.inr (Real.log_injOn_pos hp (by norm_num : (1:ℝ)∈Set.Ioi 0) (e.trans Real.log_one.symm)))
    by_cases h : cut u=0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (cut_le _)) (div_pos (lt_of_le_of_ne (cut_nonneg _) (Ne.symm h)) (hm.pow_pos hn))

theorem affine_column (m : ℕ) (t : ℝ) {u : ℝ} (hu : 0≤u) :
    column m t u = scale m u*rawValue m t u + ∑ j : Fin m,a t (j.val+1)*shift m u j := by
  by_cases h0 : u=0
  · subst u; simp [rawValue,scale,shift,response,column,entry,cut_vanish (show (0:ℝ)≤1/2 by norm_num)]
  by_cases h1 : u=1
  · subst u; simp [rawValue,scale,shift,centre_column]
  have hp : 0<u := lt_of_le_of_ne hu (Ne.symm h0)
  have hn : Real.log u≠0 := fun e => h1 (Real.log_injOn_pos hp (by norm_num : (1:ℝ)∈Set.Ioi 0) (e.trans Real.log_one.symm))
  let x := Real.log u
  have hxp : x^(m+1) ≠ 0 := pow_ne_zero _ hn
  have p : poly t (m+1) x=1+∑ j : Fin m,a t (j.val+1)*x^(j.val+1) := by
    unfold poly; rw [Finset.sum_range_succ',Fin.sum_univ_eq_sum_range (fun j => a t (j+1)*x^(j+1))]
    simp [a,add_comm]
  have H : u^t = 1+(∑ j : Fin m,a t (j.val+1)*x^(j.val+1))+x^(m+1)*lift t (m+1) x := by
    rw [Real.rpow_def_of_pos hp,mul_comm,exact_lift (m+1) hn]; exact congrArg (fun y => y+x^(m+1)*lift t (m+1) x) p
  have es : ∑ j : Fin m,a t (j.val+1)*shift m u j =
      (-cut u/x^(m+1))*∑ j : Fin m,a t (j.val+1)*x^(j.val+1) := by
    simp [shift,h0,h1,x,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [es]
  simp only [column,entry,zero_frequency,mul_zero,Real.rpow_zero,mul_one,zero_add,rawValue,h1,
    if_false,scale,h0,or_self,response,H]
  change _ = ((1-cut u)+cut u/x^(m+1))*_+_
  change cut u*lift t (m+1) x + (1-cut u)*(1+(∑ j : Fin m,a t (j.val+1)*x^(j.val+1))+x^(m+1)*lift t (m+1) x) - (1-cut u) = _
  generalize (∑ j : Fin m,a t (j.val+1)*x^(j.val+1)) = A
  generalize lift t (m+1) x = B
  generalize hD : x^(m+1)=D
  rw [hD] at hxp
  field_simp only [hxp]; ring

theorem residual_add {N J Q : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (l : Matrix N J ℝ) (u v : Matrix N Q ℝ) :
    residual l (u+v)=residual l u+residual l v := by
  simp only [EndpointProjection.residual,coeff,Matrix.mul_add]; abel

theorem residual_smul {N J Q : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (l : Matrix N J ℝ) (c : ℝ) (u : Matrix N Q ℝ) :
    residual l (c • u)=c • residual l u := by
  simp only [EndpointProjection.residual,coeff,Matrix.mul_smul,smul_sub]

theorem residual_lower {N J Q : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (l : Matrix N J ℝ) (u : Matrix J Q ℝ) (hr : IsUnit (l.transpose*l).det) :
    residual l (l*u)=0 := by
  rw [EndpointProjection.residual,coeff,←Matrix.mul_assoc l.transpose,←Matrix.mul_assoc (l.transpose*l)⁻¹,Matrix.nonsing_inv_mul _ hr,Matrix.one_mul,sub_self]

variable {N : Type*} [Fintype N]
def values (m : ℕ) (t sc : N → ℝ) (u : ℝ) : Matrix N (Fin 1) ℝ :=
  fun i _ => sc i*rawValue m (t i) u
def phys (m : ℕ) (t sc : N → ℝ) (u : ℝ) : EuclideanSpace ℝ N :=
  vec (fun i => residual (lower m t sc) (values m t sc u) i 0)

theorem rank {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m≤Fintype.card N) :
    0<((lower m t sc).transpose * lower m t sc).det := by
  classical
  apply EndpointBinet.positive_mixed_gram
  · intro f hf; exact mul_self_pos.mpr (lower_ne hm ht hp hw f hf)
  · obtain ⟨f⟩ : Nonempty (Fin m ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using dim)
    exact ⟨f,f.injective⟩

theorem physical_factor {m : ℕ} {t sc : N → ℝ} (hr : IsUnit ((lower m t sc).transpose * lower m t sc).det)
    {u : ℝ} (hu : 0≤u) : ray m t sc u = scale m u • phys m t sc u := by
  let l := lower m t sc
  let S : Matrix (Fin m) (Fin 1) ℝ := fun j _ => shift m u j
  have he : remote m t sc (fun _ : Fin 1 => u)= scale m u • values m t sc u+l*S := by
    ext i j
    simp only [remote,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,values,Matrix.mul_apply,l,lower,S]
    change sc i*column m (t i) u=_
    rw [affine_column m (t i) hu,mul_add,Finset.mul_sum]
    congr 1 <;> try ring

  ext i
  change residual l (remote m t sc (fun _ : Fin 1 => u)) i 0 = scale m u*residual l (values m t sc u) i 0
  rw [he,residual_add,residual_smul,residual_lower _ _ hr,add_zero]; rfl
end EndpointRaw
namespace EndpointRaw
open EndpointProjection EndpointSubgrid EndpointPhysical EndpointAperture EndpointAnchored EndpointWitness EndpointCompact
variable {N : Type*} [Fintype N]

theorem raw_tp {m p : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i)
    {x y : Fin p → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hxn : ∀ i,0≤x i) (hyn : ∀ i,0≤y i)
    (dim : m+p≤Fintype.card N) :
    0 < Matrix.det (fun i j => gram (phys m t sc) (x i) (y j)) := by
  have hr := isUnit_iff_ne_zero.mpr (rank hm ht hp hw (by omega : m≤Fintype.card N)).ne'
  let A : Matrix (Fin p) (Fin p) ℝ := fun i j => gram (phys m t sc) (x i) (y j)
  let B : Matrix (Fin p) (Fin p) ℝ := fun i j => scale m (y j)*A i j
  have hb : B.det=(∏ i,scale m (y i))*A.det := Matrix.det_mul_row _ _
  have hh : (fun i j => gram (ray m t sc) (x i) (y j)) =
      Matrix.of (fun i j => scale m (x i)*B i j) := by
    ext i j
    simp only [gram,physical_factor hr (hxn i),physical_factor hr (hyn j),real_inner_smul_left,real_inner_smul_right]
    exact mul_left_comm _ _ _
  have h := strict_gram hm ht hp hw hx hy hxn hyn dim
  rw [hh,Matrix.det_mul_column,hb] at h
  have px := Finset.prod_pos (s:=Finset.univ) (fun i _ => scale_pos hm (hxn i))
  have py := Finset.prod_pos (s:=Finset.univ) (fun i _ => scale_pos hm (hyn i))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h px.le) py.le

theorem unit_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) {c : ℝ} (hc : 0<c) :
    unit (c • u)=unit u := by
  simp [unit,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,hc.ne',mul_assoc,mul_comm,mul_left_comm]

theorem endpoint_sharp {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N)
    {T l L : ℝ} (hT : 1≤T) (hl : 0<l) (hL : l≤L) :
    let U := fun i : Set.Icc (0:ℝ) T => phys m t sc i
    let o := EndpointPhysical.centre T hT
    let S := Set.range (fun i => unit (U i))
    let C := min (pair U o (EndpointPhysical.left T hT)) (pair U o (EndpointPhysical.right T hT))
    IsLeast (ConeBudget.possible l L (unit (U o)) {w | w ∈ closure {x | ConeBudget.PositiveSpan S x} ∧ ‖w‖=1})
      (BudgetDistortion.worstSq l L C) := by
  have hr := isUnit_iff_ne_zero.mpr (rank hm ht hp hw (by omega : m≤Fintype.card N)).ne'
  have H (i : Set.Icc (0:ℝ) T) : unit (site m t sc T i)=unit (phys m t sc i) := by
    rw [site,physical_factor hr i.property.1,unit_scale _ (scale_pos hm i.property.1)]
  simpa only [pair,H] using physical_sharp hm ht hp hw dim hT hl hL

theorem physical_reading (t k c : ℝ) :
    response t (Real.exp (c-k))=Real.exp (t*(c-k))-1 := by
  simp [response,Real.rpow_def_of_pos,Real.exp_pos,mul_comm]

end EndpointRaw

