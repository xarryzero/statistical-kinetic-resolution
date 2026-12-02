import StieltjesPerturbPoly
open Finset Polynomial Matrix Set
open scoped BigOperators
namespace StieltjesPerturbMatrix
open StieltjesPerturb StieltjesPerturbPole StieltjesPerturbPoly
open StieltjesGram (vec poly eval_poly deg_poly)
noncomputable section

def kernel {r : ℕ} (w k : ℝ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun i j => w*(vec r k i*vec r k j)
def G {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ) :=
    (∑ i,kernel (r:=r) (w i) (x i)) + ∑ j,kernel (η*a j) (p j)
def K {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ) :=
  vec r z ⬝ᵥ ((G p a x w η)⁻¹ *ᵥ vec r z)

theorem kernel_pair {r : ℕ} (w k : ℝ) (c d : Fin (r+1) → ℝ) :
    c ⬝ᵥ (kernel w k *ᵥ d)=w*((poly c).eval k)*((poly d).eval k) := by
  have mv : kernel w k *ᵥ d=fun i=>w*vec r k i*(d ⬝ᵥ vec r k) := by
    funext i; simp only [Matrix.mulVec,kernel,of_apply,dotProduct,mul_sum]
    apply sum_congr rfl; intro _ _; ring
  rw [mv,eval_poly,eval_poly]; unfold dotProduct
  calc _=∑ i,(w*(∑ j,d j*vec r k j))*(c i*vec r k i) := by apply sum_congr rfl; intro _ _; ring
       _=_ := by rw [←mul_sum]; ring

theorem form {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ) (c d : Fin (r+1) → ℝ) :
    c ⬝ᵥ (G p a x w η *ᵥ d)= (∑ i,w i*(poly c).eval (x i)*(poly d).eval (x i)) +
      η*∑ j,a j*(poly c).eval (p j)*(poly d).eval (p j) := by
  have each {n : ℕ} (s : Finset (Fin n)) (y u : Fin n → ℝ) :
      c ⬝ᵥ ((∑ i ∈ s,kernel (u i) (y i)) *ᵥ d)=∑ i∈s,u i*(poly c).eval (y i)*(poly d).eval (y i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,add_mulVec,dotProduct_add,kernel_pair,ih]
  rw [G,add_mulVec,dotProduct_add,each,each,mul_sum]; congr 1; apply sum_congr rfl; intro _ _; ring

theorem diag {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ) (c : Fin (r+1) → ℝ) :
    c ⬝ᵥ (G p a x w η *ᵥ c)=risk p a x w η (poly c) := by
  rw [form]; simp only [risk,pow_two,mul_assoc]

theorem symm_pair {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ) (c d : Fin (r+1) → ℝ) :
    c ⬝ᵥ (G p a x w η *ᵥ d)=d ⬝ᵥ (G p a x w η *ᵥ c) := by
  rw [form,form]; simp only [mul_right_comm]

theorem from_poly {r} (Q : ℝ[X]) (hd : Q.natDegree≤r) :
    poly (fun i : Fin (r+1) => Q.coeff i.val)=Q := by
  unfold poly; simp only [C_mul_X_pow_eq_monomial]
  rw [Fin.sum_univ_eq_sum_range (fun i=>monomial i (Q.coeff i))]
  exact (Q.as_sum_range' (r+1) (Nat.lt_succ_of_le hd)).symm

theorem poly_inj {r} (c : Fin (r+1) → ℝ) (h : poly c=0) : c=0 := by
  funext i; have eq := congrArg (fun p : ℝ[X] => p.coeff i.val) h
  simp [poly,finset_sum_coeff,coeff_C_mul,coeff_X_pow] at eq
  simpa [Fin.val_inj] using eq

theorem strict_pos {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ)
    (hx : Function.Injective x) (hw : ∀ i,0<w i) (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j)
    (hp : ∀ j i,p j≠x i) (hη : 0<η) (c : Fin (r+1) → ℝ) (hn : c≠0) :
    0<c ⬝ᵥ (G p a x w η *ᵥ c) := by
  rw [diag]; unfold risk
  let Q := poly c
  have h0 (i : Fin r) : 0≤w i*(Q.eval (x i))^2 := mul_nonneg (hw i).le (sq_nonneg _)
  have h1 (j : Fin m) : 0≤a j*(Q.eval (p j))^2 := mul_nonneg (ha j) (sq_nonneg _)
  have h0s := sum_nonneg (s:=univ) fun i _=>h0 i
  have h1s := sum_nonneg (s:=univ) fun j _=>h1 j
  obtain ⟨k,hk⟩ := hact
  by_contra! neg
  change _ + _ ≤0 at neg
  have hzero : Q=0 := by
    have hnot : p k∉Set.range x := by rintro ⟨i,hi⟩; exact hp k i hi.symm
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v:=Fin.cons (p k) x) univ
      (Fin.cons_injective_of_injective hnot hx).injOn
    · rw [card_univ,Fintype.card_fin]; apply degree_le_natDegree.trans_lt
      exact_mod_cast (Nat.lt_succ_of_le (deg_poly c))
    · intro i _; refine Fin.cases ?_ (fun j => ?_) i
      · change Q.eval (p k)=0
        by_contra hh
        have hpos := mul_pos hk (sq_pos_of_ne_zero hh)
        have hle := single_le_sum (s:=univ) (fun j _=>h1 j) (mem_univ k)
        have posSum := hpos.trans_le hle
        exact (not_lt_of_ge neg) (by change 0< (∑ i,w i*(Q.eval (x i))^2)+η*∑ j,a j*(Q.eval (p j))^2; positivity)
      · change Q.eval (x j)=0
        by_contra hh
        have hpos := mul_pos (hw j) (sq_pos_of_ne_zero hh)
        have hle := single_le_sum (s:=univ) (fun j _=>h0 j) (mem_univ j)
        have posSum := hpos.trans_le hle
        exact (not_lt_of_ge neg) (by change 0< (∑ i,w i*(Q.eval (x i))^2)+η*∑ j,a j*(Q.eval (p j))^2; positivity)
  exact hn (poly_inj c hzero)

theorem determinant {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ)
    (hp : ∀ c : Fin (r+1) → ℝ, c≠0 → 0<c ⬝ᵥ (G p a x w η *ᵥ c)) :
    IsUnit (G p a x w η).det := by
  apply (G p a x w η).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c d he
  by_contra hn
  have hpos := hp (c-d) (sub_ne_zero.mpr hn)
  rw [mulVec_sub,he,sub_self,dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

theorem inverse_min {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ)
    (hp : ∀ c : Fin (r+1) → ℝ, c≠0 → 0<c ⬝ᵥ (G p a x w η *ᵥ c))
    (hg : 0<Real.sqrt (ClusterCardinal.massScale x w z)) :
    0<K p a x w z η ∧
      IsLeast (polySet p a x w z η) ((ClusterCardinal.massScale x w z*K p a x w z η)⁻¹) := by
  let M:=G p a x w η
  let k:=K p a x w z η
  let g:=Real.sqrt (ClusterCardinal.massScale x w z)
  let b:=M⁻¹ *ᵥ vec r z
  have Mb : M *ᵥ b=vec r z := by
    dsimp [b]; rw [mulVec_mulVec,M.mul_nonsing_inv (determinant _ _ _ _ _ hp),one_mulVec]
  have bn : b≠0 := by
    intro h; rw [h,mulVec_zero] at Mb
    have hh := congrFun Mb 0; norm_num [vec] at hh
  have bk : b ⬝ᵥ vec r z=k := dotProduct_comm _ _
  have hk : 0<k := by
    have hh := hp b bn; change 0<b ⬝ᵥ (M *ᵥ b) at hh; rwa [Mb,bk] at hh
  let s := (g*k)⁻¹
  have gs : g*(s*k)=1 := by dsimp [s,g]; field_simp [hg.ne',hk.ne']
  have g2 : g^2=ClusterCardinal.massScale x w z := Real.sq_sqrt (Real.sqrt_pos.mp hg).le
  have val : (ClusterCardinal.massScale x w z*k)⁻¹=s^2*k := by
    rw [←g2]; dsimp [s]; field_simp [(show 0<g from hg).ne',hk.ne']; ring
  refine ⟨hk,?_,?_⟩
  · refine ⟨poly (s • b),deg_poly _,?_,?_⟩
    · rw [eval_poly,smul_dotProduct,smul_eq_mul,bk]; exact gs
    · rw [←diag]; change _=(s • b) ⬝ᵥ (M *ᵥ (s • b))
      rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,Mb,bk,val]; ring
  · rintro _ ⟨Q,hQ,hn,rfl⟩
    let c : Fin (r+1) → ℝ := fun i=>Q.coeff i.val
    have rep : poly c=Q := from_poly Q hQ
    rw [←rep,eval_poly] at hn
    change g*(c ⬝ᵥ vec r z)=1 at hn
    have cq : c ⬝ᵥ vec r z=s*k := mul_left_cancel₀ hg.ne' (hn.trans gs.symm)
    have sym : b ⬝ᵥ (M *ᵥ c)=s*k := (symm_pair _ _ _ _ _ _ _).trans (by rw [Mb,cq])
    have nn : 0≤(c-s • b) ⬝ᵥ (M *ᵥ (c-s • b)) := by
      by_cases h : c-s • b=0
      · rw [h,zero_dotProduct]
      · exact (hp _ h).le
    rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_sub,
        dotProduct_smul,dotProduct_smul,Mb,cq,sym,bk] at nn
    simp only [smul_eq_mul] at nn
    rw [←rep,←diag,val]; change s^2*k ≤ c ⬝ᵥ (M *ᵥ c)
    linarith only [nn]

/-- Finite tolerance error in the *actual monomial inverse Gram value*, valid at all positive spacings. -/
theorem inverse_gram_error {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η L eps : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hp : ∀ j,p j≤0) (hδ : ∀ i,|ClusterGram.scale x w z i|≤eps) (hη : 0<η) :
    |(ClusterCardinal.massScale x w z*K p a x w z η)⁻¹-
      (F (t p a x w z η)-2*(F (t p a x w z η))^2*corr p a x w z)| ≤
      (F (t p a x w z η))^2*max 1 (t p a x w z η)*(r*(eps/L)^2) := by
  have sep (j : Fin m) (i : Fin r) : p j≠x i := by linarith [hp j,hxl i]
  have hp' := strict_pos p a x w η hx hw ha hact sep hη
  obtain ⟨_,hm⟩ := inverse_min p a x w z η hp' (ClusterGram.evalBasis hr x w z hx hz hw).1
  have eq := poly_set hr p a x w z η hx hz hw sep (cpos _ _ _ ha hact sep).ne'
  rw [←hm.csInf_eq,eq]
  exact finite_error hr p a x w z η L eps hx hz hw ha hact hL hxl hp hδ hη

end
end StieltjesPerturbMatrix