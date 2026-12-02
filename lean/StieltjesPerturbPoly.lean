import StieltjesPerturbPole
import StieltjesGram
open Finset Set Polynomial Matrix
open scoped BigOperators
namespace StieltjesPerturbPoly
open StieltjesPerturb StieltjesPerturbPole ClusterGram
noncomputable section

def fam {r} (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ) :=
  C (1-ip (v x w z) c)*basisLast x w z + ∑ i,C (c i)*basisLower x w i

def risk {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (η : ℝ) (Q : ℝ[X]) :=
  (∑ i,w i*(Q.eval (x i))^2)+η*∑ j,a j*(Q.eval (p j))^2

def polySet {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ) :=
  {k : ℝ | ∃ Q : ℝ[X], Q.natDegree≤r ∧ Real.sqrt (ClusterCardinal.massScale x w z)*Q.eval z=1 ∧
    k=risk p a x w η Q}

theorem at_ref {r} (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ)
    (hx : Function.Injective x) (hw : ∀ i,0<w i) (j : Fin r) :
    (fam x w z c).eval (x j)= c j/Real.sqrt (w j) := by
  simp only [fam,eval_add,eval_mul,eval_C,eval_finset_sum]
  rw [(referenceBasis x w z hx hw j j).2]
  simp only [(referenceBasis x w z hx hw _ j).1,mul_zero,zero_add,mul_ite,ite_mul,mul_one]
  simp [div_eq_mul_inv]

theorem at_query {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i) :
    Real.sqrt (ClusterCardinal.massScale x w z)*(fam x w z c).eval z=1 := by
  obtain ⟨_,h1,h2,_⟩ := evalBasis hr x w z hx hz hw
  unfold fam; simp only [eval_add,eval_mul,eval_C,eval_finset_sum,mul_add,mul_sum]
  rw [mul_left_comm _ (1-_) _,h2,mul_one]
  unfold ip
  simp_rw [mul_left_comm _ (c _) _,h1,mul_comm (c _) (v _ _ _ _)]
  ring

theorem fam_degree {r} (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ) : (fam x w z c).natDegree≤r := by
  unfold fam
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_C_mul_le _ _).trans
    unfold basisLast; apply (natDegree_C_mul_le _ _).trans; simp [P,factors]
  · apply natDegree_sum_le_of_forall_le; intro i _
    apply (natDegree_C_mul_le _ _).trans
    unfold basisLower; apply (natDegree_C_mul_le _ _).trans
    simp [R,factors]

theorem covers {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (Q : ℝ[X]) (hd : Q.natDegree≤r) (he : Real.sqrt (ClusterCardinal.massScale x w z)*Q.eval z=1) :
    Q=fam x w z (fun i=>Q.eval (x i)*Real.sqrt (w i)) := by
  let c := fun i=>Q.eval (x i)*Real.sqrt (w i)
  have hnot : z∉Set.range x := by rintro ⟨i,hi⟩; exact hz i hi.symm
  have deg {f : ℝ[X]} (h : f.natDegree≤r) : f.degree<((univ : Finset (Fin (r+1))).card : WithBot ℕ) := by
    rw [card_univ,Fintype.card_fin]
    apply (degree_le_natDegree).trans_lt
    exact_mod_cast (Nat.lt_succ_of_le h)
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v:=Fin.cons z x) univ
    (Fin.cons_injective_of_injective hnot hx).injOn (deg hd) (deg (fam_degree x w z c))
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · change Q.eval z=(fam x w z c).eval z
    exact mul_left_cancel₀ (evalBasis hr x w z hx hz hw).1.ne' (he.trans (at_query hr x w z c hx hz hw).symm)
  · change Q.eval (x j)=(fam x w z c).eval (x j)
    rw [at_ref _ _ _ _ hx hw]; dsimp [c]; field_simp [(Real.sqrt_pos.mpr (hw j)).ne']

theorem at_pole {r m} (p : Fin m → ℝ) (x w : Fin r → ℝ) (z : ℝ)
    (c : Fin r → ℝ) (j : Fin m) (hd : signedD x w z≠0) (hp : ∀ i,p j≠x i) :
    (fam x w z c).eval (p j)=(P x).eval (p j)/signedD x w z *
      (1-ip (v x w z) c+ip (channels p x w z j) c) := by
  simp only [fam,basisLast,basisLower,eval_add,eval_mul,eval_C,eval_finset_sum,mul_add]
  congr 1
  · ring
  · unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _
    unfold channels scale
    rw [←factorSeparation x i (p j)]
    have gap := sub_ne_zero.mpr (hp i)
    by_cases hs : Real.sqrt (w i)*ClusterCardinal.slope x i=0
    · simp [hs]
    field_simp [gap,hd,hs]; ring

theorem risk_eq {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (hsep : ∀ j i,p j≠x i) (hc : Cval p a x≠0) (c : Fin r → ℝ) :
    risk p a x w η (fam x w z c)=J (t p a x w z η) (weights p a x) (v x w z) (channels p x w z) c := by
  have hd : signedD x w z≠0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) (evalBasis hr x w z hx hz hw).1.ne'
  unfold risk J q
  congr 1
  · apply sum_congr rfl; intro i _
    rw [at_ref _ _ _ _ hx hw,div_pow,Real.sq_sqrt (hw i).le]; field_simp [(hw i).ne']
  · rw [mul_sum,mul_sum]; apply sum_congr rfl; intro j _
    rw [at_pole _ _ _ _ _ j hd (hsep j)]
    unfold t weights; field_simp [hc,hd]; ring

theorem poly_set {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (hsep : ∀ j i,p j≠x i) (hc : Cval p a x≠0) :
    polySet p a x w z η = range (J (t p a x w z η) (weights p a x) (v x w z) (channels p x w z)) := by
  ext k; constructor
  · rintro ⟨Q,hd,he,rfl⟩
    rw [covers hr x w z hx hz hw Q hd he]
    exact ⟨_,(risk_eq hr p a x w z η hx hz hw hsep hc _).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fam x w z c,fam_degree _ _ _ _,at_query hr x w z c hx hz hw,(risk_eq hr p a x w z η hx hz hw hsep hc _).symm⟩
end
end StieltjesPerturbPoly