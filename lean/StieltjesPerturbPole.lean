import StieltjesPerturb
import ClusterGram

open Finset Set Polynomial
open scoped BigOperators
namespace StieltjesPerturbPole
open StieltjesPerturb ClusterGram
noncomputable section

def Cval {r m} (p a : Fin m → ℝ) (x : Fin r → ℝ) := ∑ j,a j*((P x).eval (p j))^2
def weights {r m} (p a : Fin m → ℝ) (x : Fin r → ℝ) (j : Fin m) :=
  a j*((P x).eval (p j))^2/Cval p a x
def Ci {r m} (p a : Fin m → ℝ) (x : Fin r → ℝ) (i : Fin r) :=
  -(∑ j,a j*(R x i).eval (p j)*(P x).eval (p j))
def channels {r m} (p : Fin m → ℝ) (x w : Fin r → ℝ) (z : ℝ) (j : Fin m) (i : Fin r) :=
  scale x w z i/(p j-x i)
def t {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η : ℝ) :=
  η*Cval p a x/(signedD x w z)^2
def corr {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z : ℝ) :=
  ∑ i,(v x w z i)^2*(z-x i)*Ci p a x i/Cval p a x

theorem cpos {r m} (p a : Fin m → ℝ) (x : Fin r → ℝ)
    (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j) (hgap : ∀ j i,p j≠x i) :
    0<Cval p a x := by
  obtain ⟨j,hj⟩ := hact
  have hp : (P x).eval (p j) ≠0 := by
    simp only [P,factors,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hgap j i))
  exact sum_pos' (fun i _ => mul_nonneg (ha i) (sq_nonneg _)) ⟨j,mem_univ _,mul_pos hj (sq_pos_of_ne_zero hp)⟩

theorem prob {r m} (p a : Fin m → ℝ) (x : Fin r → ℝ)
    (ha : ∀ j,0≤a j) (h : 0<Cval p a x) :
    (∀ j,0≤weights p a x j) ∧ ∑ j,weights p a x j=1 := by
  refine ⟨fun j => div_nonneg (mul_nonneg (ha _) (sq_nonneg _)) h.le,?_⟩
  simp only [weights,←sum_div]; exact div_self h.ne'

theorem scale_v {r} (x w : Fin r → ℝ) (z : ℝ) (i : Fin r) (hz : z≠x i) :
    scale x w z i=v x w z i*(z-x i) := by
  unfold scale signedD v ClusterCardinal.cardinalAt
  by_cases hs : ClusterCardinal.slope x i=0
  · simp [hs]
  by_cases hw : Real.sqrt (w i)=0
  · simp [hw]
  field_simp [sub_ne_zero.mpr hz,hs,hw]; ring

theorem signed_eq {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z : ℝ)
    (hz : ∀ i,z≠x i) (hp : ∀ j i,p j≠x i) :
    signedTerm (weights p a x) (v x w z) (channels p x w z) = -corr p a x w z := by
  unfold signedTerm ip
  simp only [mul_sum]
  rw [sum_comm]; unfold corr; rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _
  unfold Ci
  simp only [neg_div, mul_neg,neg_neg,←mul_div_assoc, mul_sum,sum_div]
  apply sum_congr rfl; intro j _
  have he := factorSeparation x i (p j)
  unfold weights channels
  rw [scale_v _ _ _ _ (hz i),←he]
  have gap := sub_ne_zero.mpr (hp j i)
  simp only [div_eq_mul_inv]
  by_cases hc : Cval p a x=0
  · simp [hc]
  field_simp [gap,hc]; ring

theorem width_le {r m} (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z L eps : ℝ)
    (hL : 0<L) (hx : ∀ i,L≤x i) (hp : ∀ j,p j≤0)
    (hδ : ∀ i,|scale x w z i|≤eps)
    (hpos : ∀ j,0≤weights p a x j) (hs : ∑ j,weights p a x j=1) :
    width (weights p a x) (channels p x w z) ≤ r*(eps/L)^2 := by
  have hh (j : Fin m) (i : Fin r) : |channels p x w z j i| ≤ eps/L := by
    rw [channels,abs_div,abs_of_neg (by linarith [hp j,hx i] : p j-x i<0)]
    exact div_le_div₀ ((abs_nonneg _).trans (hδ i)) (hδ i) hL (by linarith [hx i,hp j])
  have hn (j : Fin m) : q (channels p x w z j) ≤ r*(eps/L)^2 := by
    unfold q
    calc _ ≤ ∑ _ : Fin r,(eps/L)^2 := sum_le_sum fun i _ => by
               simpa using pow_le_pow_left₀ (abs_nonneg _) (hh j i) 2
         _ = _ := by simp
  calc _ ≤ ∑ j,weights p a x j*(r*(eps/L)^2) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hn j) (hpos j)
       _ = _ := by rw [←sum_mul,hs,one_mul]

theorem finite_error {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η L eps : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hp : ∀ j,p j≤0) (hδ : ∀ i,|scale x w z i|≤eps) (hη : 0<η) :
    |extremum (t p a x w z η) (weights p a x) (v x w z) (channels p x w z) -
      (F (t p a x w z η)-2*(F (t p a x w z η))^2*corr p a x w z)| ≤
      (F (t p a x w z η))^2*max 1 (t p a x w z η)*(r*(eps/L)^2) := by
  have sep (j : Fin m) (i : Fin r) : p j≠x i := by linarith [hp j,hxl i]
  have hc := cpos p a x ha hact sep
  obtain ⟨hpos,hs⟩ := prob p a x ha hc
  obtain ⟨hroot,_,_,he⟩ := evalBasis hr x w z hx hz hw
  have hd : signedD x w z≠0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) hroot.ne'
  have ht : 0<t p a x w z η := div_pos (mul_pos hη hc) (sq_pos_of_ne_zero hd)
  obtain ⟨hlo,hhi⟩ := signed_sandwich ht _ hpos hs _ he (channels p x w z)
  rw [signed_eq p a x w z hz sep] at hlo hhi
  have bound := width_le p a x w z L eps hL hxl hp hδ hpos hs
  let f := F (t p a x w z η)
  let T := t p a x w z η
  have hn : 0≤(r:ℝ)*(eps/L)^2 := by positivity
  have ll : f^2*width (weights p a x) (channels p x w z)≤f^2*max 1 T*(r*(eps/L)^2) := by
    calc _≤f^2*(r*(eps/L)^2) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
         _≤_ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg f) (sub_nonneg.mpr (le_max_left 1 T))) hn]
  have uu : T*f^2*width (weights p a x) (channels p x w z)≤f^2*max 1 T*(r*(eps/L)^2) := by
    calc _≤T*f^2*(r*(eps/L)^2) := mul_le_mul_of_nonneg_left bound (mul_nonneg ht.le (sq_nonneg _))
         _≤_ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg f) (sub_nonneg.mpr (le_max_right 1 T))) hn]
  dsimp only [f,T] at ll uu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end StieltjesPerturbPole