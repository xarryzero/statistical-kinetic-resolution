import ClusterScalarPivot
open Finset Set Polynomial
open scoped BigOperators
noncomputable section
namespace ClusterScalarFinite
open ClusterScalarAllocation ClusterScalarMenu ClusterScalarExchange ClusterScalarPivot
variable {I : Type*} [Fintype I] [DecidableEq I]

def cost {m} (t h : I→ℝ) (pick : Fin (m+1)→I) := ∑i,|extractor (t ∘ pick) (h ∘ pick) i|

omit [Fintype I] [DecidableEq I] in
theorem certificate {m : ℕ} (t h : I→ℝ) (ht : Function.Injective t) (hp : ∀i,0<h i)
    (p : Fin (m+1)→I) (ip : Function.Injective p)
    (best : ∀q : Fin (m+1)→I,Function.Injective q → cost t h p≤cost t h q) (s : I) :
    |h s*(fit (t ∘ p) (h ∘ p)).eval (t s)| ≤ (cost t h p)⁻¹ := by
  classical
  let x := t ∘ p
  let b := h ∘ p
  let a := extractor x b
  let T := ∑i,|a i|
  let z := fun i=>axis (a i)/T
  let P := fit x b
  let v := evaluation x b (t s) (h s)
  have ix : Function.Injective x := ht.comp ip
  have bn : ∀i,b i≠0 := fun i=>(hp _).ne'
  have an (i) : a i≠0 := inv_ne_zero (mul_ne_zero (bn _) (ClusterCardinal.slope_ne_zero ix i))
  obtain ⟨tp,_,_,zg,_,_⟩ := plane a an
  obtain ⟨reg,eval⟩ := realize x b z ix bn zg
  have ev (i) : b i*P.eval (x i)=z i := eval i
  have evsum : (∑i,v i*axis (a i))/T = h s*P.eval (t s) := by
    have obs := (reconstruction x b ix bn P reg.1 (t s) (h s)).1
    rw [sum_div]
    refine Eq.trans (sum_congr rfl (fun i _=>?_)) obs
    rw [ev];dsimp [v,z];ring
  by_contra! viol
  change T⁻¹ < |h s*P.eval (t s)| at viol
  have extp : ∀i,p i≠s := by
    rintro i rfl
    change T⁻¹ < |b i*P.eval (x i)| at viol
    rw [ev,show |z i|=T⁻¹ by dsimp [z];rw [abs_div,abs_of_pos tp];dsimp [axis];split <;> simp [T]] at viol
    exact (lt_irrefl _ viol)
  have bad : 1 < abs (∑i,v i*axis (a i)) := by
    rw [←evsum,abs_div,abs_of_pos tp,←one_div] at viol
    exact (div_lt_div_iff_of_pos_right tp).mp viol
  obtain ⟨j,r,rj,improve⟩:=exchange a v an bad
  let q := Function.update p j s
  have iq : Function.Injective q := by
    intro i k eq
    by_cases ei : i=j
    · subst i
      by_cases ek : k=j
      · exact ek.symm
      · exact False.elim (extp k (by simpa [q,Function.update_of_ne ek] using eq.symm))
    · by_cases ek : k=j
      · subst k;exact False.elim (extp i (by simpa [q,Function.update_of_ne ei] using eq))
      · apply ip;simpa [q,Function.update_of_ne ei,Function.update_of_ne ek] using eq
  have comp (f : I→ℝ) : f ∘ q=Function.update (f ∘ p) j (f s) := by
    funext i;by_cases e : i=j <;> simp [q,e,Function.comp_apply,Function.update_apply]
  have iu : Function.Injective (Function.update x j (t s)) := comp t ▸ (ht.comp iq)
  have rep := update_extractor x b ix bn (t s) (h s) (hp s).ne' j r rj iu
  have smaller : cost t h q < cost t h p := by
    unfold cost;rw [comp t,comp h]
    exact rep ▸ improve
  exact (not_lt_of_ge (best q iq)) smaller

/-- All finite menus with distinct times. A least-cost square subgrid exists,
its barycentric allocation is globally optimal, and the optimum value is the
square of its reciprocal cost. No off-grid inequality or LP optimum is assumed. -/
theorem optimal {m : ℕ} (t h : I→ℝ) (ht : Function.Injective t) (hp : ∀i,0<h i)
    (enough : ∃ p : Fin (m+1)→I,Function.Injective p) :
    ∃ p : Fin (m+1)→I, Function.Injective p ∧
      (∀q : Fin (m+1)→I,Function.Injective q → cost t h p ≤ cost t h q) ∧
      let T := cost t h p
      let π := allocate p (fun i=>|extractor (t ∘ p) (h ∘ p) i|/T)
      (∀i,0≤π i) ∧ ∑i,π i=1 ∧ IsLeast (weightedValues m t h π) (T⁻¹^2) ∧
      (∀q : I→ℝ,(∀i,0≤q i) → (∑i,q i)=1 → sInf (weightedValues m t h q) ≤ T⁻¹^2) := by
  classical
  let S := (univ : Finset (Fin (m+1)→I)).filter Function.Injective
  have ex : S.Nonempty := by obtain ⟨p,ip⟩:=enough;exact ⟨p,mem_filter.mpr ⟨mem_univ _,ip⟩⟩
  obtain ⟨p,ps,best⟩:=S.exists_min_image (cost t h) ex
  have ip := (mem_filter.mp ps).2
  have bp (q) (iq : Function.Injective q) := best q (mem_filter.mpr ⟨mem_univ _,iq⟩)
  exact ⟨p,ip,bp,certifiedOptimal t h p (ht.comp ip) hp (certificate t h ht hp p ip bp)⟩

end ClusterScalarFinite
