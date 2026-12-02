import ConeExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Set
open scoped BigOperators
namespace StieltjesPerturb
noncomputable section

def ip {r : ℕ} (x y : Fin r → ℝ) := ∑ i, x i*y i
def q {r : ℕ} (x : Fin r → ℝ) := ∑ i, (x i)^2
def F (t : ℝ) := t/(1+t)
def J {r m : ℕ} (t : ℝ) (u : Fin m → ℝ) (e : Fin r → ℝ)
    (b : Fin m → Fin r → ℝ) (x : Fin r → ℝ) :=
  q x+t*∑ j, u j*(1-ip e x+ip (b j) x)^2
def extremum {r m : ℕ} (t : ℝ) (u : Fin m → ℝ) (e : Fin r → ℝ)
    (b : Fin m → Fin r → ℝ) := sInf (range (J t u e b))
def signedTerm {r m : ℕ} (u : Fin m → ℝ) (e : Fin r → ℝ) (b : Fin m → Fin r → ℝ) :=
  ∑ j,u j*ip e (b j)
def width {r m : ℕ} (u : Fin m → ℝ) (b : Fin m → Fin r → ℝ) := ∑ j,u j*q (b j)

theorem dot_sq {r : ℕ} (x y : Fin r → ℝ) : ip x y ^2 ≤ q x*q y :=
  sum_mul_sq_le_sq_mul_sq univ x y

theorem nonneg_q {r : ℕ} (x : Fin r → ℝ) : 0≤q x := sum_nonneg (fun _ _ => sq_nonneg _)

theorem sq_shift {r : ℕ} (x e b : Fin r → ℝ) (f : ℝ) :
    q (fun i => x i-f*(e i-b i)) =
    q x-2*f*(ip e x-ip b x)+f^2*(q e-2*ip e b+q b) := by
  unfold q ip
  simp only [mul_sub,mul_add,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl; intro i _; ring

theorem point_lower {r : ℕ} (t : ℝ) (ht : 0<t) (e b x : Fin r → ℝ) (he : q e=1) :
    F t+2*(F t)^2*ip e b-(F t)^2*q b ≤ q x+t*(1-ip e x+ip b x)^2 := by
  have hx := nonneg_q (fun i => x i-F t*(e i-b i))
  rw [sq_shift,he] at hx
  have hh := mul_nonneg ht.le (sq_nonneg ((1-ip e x+ip b x)-F t/t))
  have ha : 2*F t-(F t)^2*(1+(1/t))=F t := by
    unfold F; field_simp; ring
  have rrat : t*(1-ip e x+ip b x-F t/t)^2 = t*(1-ip e x+ip b x)^2-2*(F t)*(1-ip e x+ip b x)+(F t)^2/t := by field_simp; ring
  rw [rrat] at hh
  simp only [div_eq_mul_inv,one_mul] at hh ha
  linarith only [hx,hh,ha]

theorem trial_value {r : ℕ} (t : ℝ) (ht : 0<t) (e b : Fin r → ℝ) (he : q e=1) :
    q (fun i => F t*e i)+t*(1-ip e (fun i => F t*e i)+ip b (fun i => F t*e i))^2 =
    F t+2*(F t)^2*ip e b+t*(F t)^2*(ip e b)^2 := by
  have qeq : q (fun i => F t*e i)=(F t)^2*q e := by
    unfold q; simp [mul_pow,mul_sum]
  have ip1 (a : Fin r → ℝ) : ip a (fun i => F t*e i)=F t*ip a e := by
    unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have ee : ip e e=q e := by simp [ip,q,pow_two]
  have be : ip b e=ip e b := by unfold ip; apply sum_congr rfl; intro _ _; ring
  rw [qeq,ip1,ip1,ee,be,he]
  unfold F; field_simp; ring

theorem signed_sandwich {r m : ℕ} {t : ℝ} (ht : 0<t) (u : Fin m → ℝ)
    (hu : ∀ j,0≤u j) (hs : ∑ j,u j=1) (e : Fin r → ℝ) (he : q e=1)
    (b : Fin m → Fin r → ℝ) :
    F t+2*(F t)^2*signedTerm u e b-(F t)^2*width u b ≤ extremum t u e b ∧
    extremum t u e b ≤ F t+2*(F t)^2*signedTerm u e b+t*(F t)^2*width u b := by
  have split (x : Fin r → ℝ) : J t u e b x = ∑ j,u j*(q x+t*(1-ip e x+ip (b j) x)^2) := by
    unfold J
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hs,one_mul]
    rw [mul_sum]; congr 1; apply sum_congr rfl; intro _ _; ring
  have low (x : Fin r → ℝ) : F t+2*(F t)^2*signedTerm u e b-(F t)^2*width u b ≤ J t u e b x := by
    rw [split]
    calc F t+2*(F t)^2*signedTerm u e b-(F t)^2*width u b =
        ∑ j,u j*(F t+2*(F t)^2*ip e (b j)-(F t)^2*q (b j)) := by
          simp only [signedTerm,width,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul,hs,one_mul]
          simp only [mul_sum, mul_left_comm, mul_comm, mul_assoc]
         _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (point_lower t ht e (b j) x he) (hu j)
  constructor
  · exact le_csInf (range_nonempty _) (fun _ ⟨x,h⟩ => h ▸ low x)
  · apply (csInf_le (s:=range (J t u e b)) ⟨_,fun _ ⟨x,h⟩ => h ▸ low x⟩ (mem_range_self (fun i=>F t*e i))).trans
    rw [split]; simp_rw [trial_value t ht e _ he]
    calc _ ≤ ∑ j,u j*(F t+2*(F t)^2*ip e (b j)+t*(F t)^2*q (b j)) := by
              apply sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (hu _); gcongr
              simpa only [he,one_mul] using dot_sq e (b j)
         _ = _ := by
           simp only [signedTerm,width,mul_add,sum_add_distrib,←sum_mul,hs,one_mul]
           simp only [mul_sum, mul_left_comm, mul_comm, mul_assoc]
end
end StieltjesPerturb