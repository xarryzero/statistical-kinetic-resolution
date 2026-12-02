import ClusterScalarExchange
open Finset Set Polynomial
open scoped BigOperators
noncomputable section
namespace ClusterScalarPivot
open ClusterScalarAllocation ClusterScalarMenu ClusterScalarExchange

def evaluation {m} (t h : Fin (m+1)→ℝ) (s b : ℝ) (i : Fin (m+1)) :=
  b*(Lagrange.basis univ t i).eval s/h i

theorem reconstruction {m} (t h : Fin (m+1)→ℝ) (ht : Function.Injective t) (hh : ∀i,h i≠0)
    (P : ℝ[X]) (d : P.degree < ((m+1:ℕ):WithBot ℕ)) (s b : ℝ) :
    (∑i,evaluation t h s b i*(h i*P.eval (t i)))=b*P.eval s ∧
    (∑i,extractor t h i*(h i*P.eval (t i)))=P.coeff m := by
  let y := fun i=>h i*P.eval (t i)
  have interp : interpolate t h y=P := by
    unfold interpolate
    simp only [y,mul_div_cancel_left₀ _ (hh _)]
    exact (Lagrange.eq_interpolate ht.injOn (by simpa using d)).symm
  refine ⟨?_,(leading t h y).symm.trans (congrArg (fun q:ℝ[X]=>q.coeff m) interp)⟩
  conv_rhs => rw [←interp]
  rw [interpolate,Lagrange.interpolate_apply,eval_finset_sum,mul_sum]
  apply sum_congr rfl;intro i _
  rw [eval_mul,eval_C]
  dsimp [evaluation,y]
  field_simp [hh];ring

theorem update_sum {m} (a v x : Fin (m+1)→ℝ) (j : Fin (m+1)) (r y : ℝ)
    (eq : r*v j=a j) (out : (∑i,v i*x i)=y) :
    (∑i,replaced a v j r i*(Function.update x j y i))=∑i,a i*x i := by
  classical
  have term (i) : replaced a v j r i*Function.update x j y i =
      a i*x i-r*(v i*x i)+(if i=j then r*y else 0) := by
    by_cases h : i=j
    · subst i;simp [replaced,←eq];ring
    · simp [replaced,h,Function.update_of_ne];ring
  simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,out]
  simp

theorem update_extractor {m} (t h : Fin (m+1)→ℝ) (ht : Function.Injective t) (hh : ∀i,h i≠0)
    (s b : ℝ) (bp : b≠0) (j : Fin (m+1)) (r : ℝ)
    (eq : r*evaluation t h s b j=extractor t h j)
    (ut : Function.Injective (Function.update t j s)) :
    extractor (Function.update t j s) (Function.update h j b) =
      replaced (extractor t h) (evaluation t h s b) j r := by
  classical
  let t' := Function.update t j s
  let h' := Function.update h j b
  have hn (i) : h' i≠0 := by by_cases e : i=j <;> simp [h',Function.update_apply,e,bp,hh]
  have both (y : Fin (m+1)→ℝ) :
      (∑i,extractor t' h' i*y i) = ∑i,replaced (extractor t h) (evaluation t h s b) j r i*y i := by
    let P := interpolate t' h' y
    have d : P.degree<((m+1:ℕ):WithBot ℕ) := by simpa [P,interpolate] using Lagrange.degree_interpolate_lt (s:=univ) (fun i=>y i/h' i) ut.injOn
    have values (i) : h' i*P.eval (t' i)=y i := by
      dsimp only [P]
      rw [interpolate,Lagrange.eval_interpolate_at_node _ ut.injOn (mem_univ i)]
      field_simp [hn i]
    let x := fun i=>h i*P.eval (t i)
    have xy : Function.update x j (b*P.eval s)=y := by
      funext i
      by_cases e : i=j
      · subst i;simpa [h',t'] using values j
      · simpa [x,h',t',Function.update_of_ne e] using values i
    have c := reconstruction t h ht hh P d s b
    calc _ = P.coeff m := (leading t' h' y).symm
         _ = ∑i,extractor t h i*x i := c.2.symm
         _ = _ := by rw [←xy];exact (update_sum _ _ x j r _ eq c.1).symm
  funext i
  simpa [Pi.single_apply,mul_ite] using both (Pi.single i 1)

end ClusterScalarPivot
