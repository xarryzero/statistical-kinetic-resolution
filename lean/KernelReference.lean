import KernelLocal
open Set Finset ClusterReadings
open scoped BigOperators
noncomputable section
namespace KernelReference
theorem near {r n} (hr : 0<r) (f : Fin n→ℕ→ℝ→ℝ) (R : ℝ) (rp : 0<R)
    (df : ∀k,KernelMoving.chain (2*r) (f k) R) :
    ∃ B h : ℝ,0<B ∧ 0<h ∧ ∀ (H : ℝ), 0≤H → H≤h →
    ∀ (x w : Fin r→ℝ), (∀i,0≤w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    ∀k,|lawEval w x (f k 0)-f k 0 0| ≤ B*H := by
  classical
  have z0 : (0:ℝ)∈Icc (-R) R := abs_le.mp (by simpa using rp.le : |(0:ℝ)|≤R)
  have ub (k : Fin n) : ∃b : ℝ,0≤b ∧ ∀s∈Icc (-R) R, |f k 1 s|≤b := by
    have c1 : ContinuousOn (f k 1) (Icc (-R) R) := fun s hs=>(df k 1 (by omega) s hs).continuousAt.continuousWithinAt
    have c : ContinuousOn (fun s=>|f k 1 s|) (Icc (-R) R) := c1.abs
    obtain ⟨y,_,h⟩:=isCompact_Icc.exists_isMaxOn ⟨0,z0⟩ c
    exact ⟨_,abs_nonneg _,h⟩
  choose b bn bb using ub
  let B:=1+∑j,b j
  have bp : 0<B := by dsimp [B]; linarith only [sum_nonneg (s:=univ) (fun i _=>bn i)]
  refine ⟨B,R,bp,rp,?_⟩
  intro H hH hs x w hw ws rx k
  have bk : b k≤B := (single_le_sum (fun i _=>bn i) (mem_univ k)).trans (by dsimp [B]; linarith)
  have fd i := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s sh=>(df k 0 (by omega) s sh).hasDerivWithinAt)
    (fun s sh=>by simpa only [Real.norm_eq_abs] using bb k s sh) z0 (abs_le.mp ((rx i).trans hs))
  have frac (i : Fin r) : |f k 0 (x i)-f k 0 0|≤B*H := by
    apply (by simpa only [Real.norm_eq_abs,sub_zero] using fd i : |f k 0 (x i)-f k 0 0|≤b k*|x i|).trans
    exact mul_le_mul bk (rx i) (abs_nonneg _) bp.le
  rw [show lawEval w x (f k 0)-f k 0 0=∑i,w i*(f k 0 (x i)-f k 0 0) by simp [lawEval,mul_sub,sum_sub_distrib,←sum_mul,ws]]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑i,w i*(B*H) := sum_le_sum (fun i _=>by rw [abs_mul,abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (frac i) (hw i))
    _ = _ := by rw [←sum_mul,ws,one_mul]
end KernelReference