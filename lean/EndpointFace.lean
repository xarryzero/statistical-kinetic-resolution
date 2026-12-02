import EndpointContacts
import ConeBudget
open scoped BigOperators Topology InnerProductSpace
open Set Filter EndpointContacts
noncomputable section
namespace EndpointFace

def score {n : ℕ} (t w : Fin n → ℝ) (x : ℝ) := ∑ k,w k*Real.exp (t k*x)

theorem deriv_score {n : ℕ} (t w : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (score t w) (∑ k,w k*(t k)*Real.exp (t k*x)) x := by
  apply HasDerivAt.sum; intro i _
  convert (((hasDerivAt_id x).const_mul (t i)).exp.const_mul (w i)) using 1
  simp [mul_comm,mul_left_comm,mul_assoc]

/-- Every actual interior zero of a nonnegative score costs at least two
derivative conditions, each finite boundary zero one, and a fast endpoint another one. -/
theorem face_count {n M : ℕ} {t : Fin (n+1) → ℝ} (ht : StrictMono t)
    (w : Fin (n+1) → ℝ) (hw : ∃ i,w i≠0) (z E : ℝ) (hzE : z<E)
    (I B : Finset ℝ) (hzI : z∉I) (hI : ∀ x∈I,x<E) (hB : ∀ x∈B,x=E)
    (hpos : ∀ x≤E,0≤score t w x)
    (hc : ∀ j<M,∑ k,w k*(t k)^j*Real.exp (t k*z)=0)
    (hi : ∀ x∈I, score t w x=0) (hb : ∀ x∈B,score t w x=0) :
    M+2*I.card+B.card+(if w 0=0 then 1 else 0)≤n := by
  classical
  have d : Disjoint I B := Finset.disjoint_left.mpr (fun {_} hx hb => (hI _ hx).ne (hB _ hb))
  have hzB : z∉B := fun e => hzE.ne (hB z e)
  let S := insert z (I∪B)
  let a (x : ℝ) : ℕ := if x=z then M else if x∈I then 2 else 1
  have si : ∑ y∈I,a y=2*I.card := by
    calc
      _ = ∑ _y∈I,(2:ℕ) := Finset.sum_congr rfl (fun y hy => by simp [a,show y≠z from fun h => hzI (h ▸ hy),hy])
      _ = _ := by simp [mul_comm]
  have sb : ∑ y∈B,a y=B.card := by
    calc
      _ = ∑ _y∈B,(1:ℕ) := Finset.sum_congr rfl (fun y hy => by simp [a,show y≠z from fun h => hzB (h ▸ hy),
        show y∉I from fun h => Finset.disjoint_left.mp d h hy])
      _ = _ := by simp
  have cnt : ∑ y∈S,a y=M+2*I.card+B.card := by
    rw [Finset.sum_insert (show z∉I∪B by simpa using And.intro hzI hzB),Finset.sum_union d,si,sb]
    simp [a,add_assoc]
  have H := finite_and_infinite ht w hw S a (by
    intro x hx j hj
    by_cases e : x=z
    · subst x; exact hc j (by simpa [a] using hj)
    · rcases Finset.mem_union.mp ((Finset.mem_insert.mp hx).resolve_left e) with hI'|hB'
      · have bound : j<2 := by simpa [a,e,hI'] using hj
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
        · simpa [score] using hi x hI'
        · have loc : IsLocalMin (score t w) x := by
            filter_upwards [Iio_mem_nhds (hI x hI')] with y hy
            rw [hi x hI']; exact hpos y hy.le
          simpa using loc.hasDerivAt_eq_zero (deriv_score t w x)
      · have nb : x∉I := fun h => Finset.disjoint_left.mp d h hB'
        have h0 : j=0 := by simp [a,e,nb] at hj; omega
        subst j; simpa [score] using hb x hB')
  rwa [cnt] at H

end EndpointFace
namespace EndpointFace
open Set Filter
/-- In the one-surplus regime an exposing score touches at most one endpoint
away from its central order-M zero, and has no finite interior contact. -/
theorem one_surplus {M : ℕ} {t : Fin ((M+1)+1) → ℝ} (ht : StrictMono t)
    (w : Fin ((M+1)+1) → ℝ) (hw : ∃ i,w i≠0) {z E : ℝ} (hzE : z<E)
    (hpos : ∀ x≤E,0≤score t w x)
    (hc : ∀ j<M,∑ k,w k*(t k)^j*Real.exp (t k*z)=0) :
    (∀ x<E,x≠z → 0<score t w x) ∧ (score t w E≠0 ∨ w 0≠0) := by
  classical
  constructor
  · intro x hx hn
    refine lt_of_le_of_ne (hpos x hx.le) ?_
    intro h
    have H := face_count ht w hw z E hzE {x} ∅ (by simpa using Ne.symm hn)
      (by simpa using hx) (by simp) hpos hc (by simpa using h.symm) (by simp)
    simp only [Finset.card_singleton,Finset.card_empty,add_zero,mul_one] at H
    omega
  · by_contra! h
    have H := face_count ht w hw z E hzE ∅ {E} (by simp) (by simp) (by simp)
      hpos hc (by simp) (by simpa using h.1)
    simp [h.2] at H
end EndpointFace

