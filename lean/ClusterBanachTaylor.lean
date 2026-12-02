import ClusterBanachPlan
import Mathlib.Analysis.Calculus.Taylor

/-! The quotient-normalized Taylor curve extends at the collision centre; its
limit follows from the actual local C^M Taylor expansion rather than an
assumption on a compact normalized slice. -/
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ClusterBanachTaylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def J (f : ℝ→E) (s : Set ℝ) (j : ℕ) : E :=
  (j.factorial:ℝ)⁻¹ • iteratedDerivWithin j f s 0

theorem projectedTaylor (M : ℕ) (Mp : 0<M) (f : ℝ→E) (s : Set ℝ)
    (P : E→L[ℝ] F) (low : ∀j,0<j → j<M → P (J f s j)=0) (x : ℝ) :
    P (taylorWithinEval f M s 0 x) = P (f 0)+x^M • P (J f s M) := by
  have base (k : ℕ) (hk : k<M) : P (taylorWithinEval f k s 0 x)=P (f 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [taylorWithinEval_succ,map_add,ih (by omega),sub_zero]
      have eq : ((↑k+1)*(k.factorial:ℝ))⁻¹*x^(k+1) =
          x^(k+1)*((k+1).factorial:ℝ)⁻¹ := by simp [Nat.factorial_succ,mul_comm]
      rw [eq,mul_smul,map_smul,←J,low _ (by omega) hk,smul_zero,add_zero]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt Mp)
  rw [hk,taylorWithinEval_succ,map_add,base _ (by omega),sub_zero]
  have eq : ((↑k+1)*(k.factorial:ℝ))⁻¹*x^(k+1) =
          x^(k+1)*((k+1).factorial:ℝ)⁻¹ := by simp [Nat.factorial_succ,mul_comm]
  rw [eq,mul_smul,map_smul]; rfl

theorem topLimit {M : ℕ} (Mp : 0<M) (f : ℝ→E) (s : Set ℝ)
    (cv : Convex ℝ s) (nh : s∈𝓝 (0:ℝ)) (reg : ContDiffOn ℝ M f s)
    (P : E→L[ℝ] F) (low : ∀j,0<j → j<M → P (J f s j)=0) :
    Tendsto (fun x : ℝ=>(x^M)⁻¹ • P (f x-f 0)) (𝓝[≠] 0) (𝓝 (P (J f s M))) := by
  have h := taylor_tendsto cv (mem_of_mem_nhds nh) reg
  rw [nhdsWithin_eq_nhds.mpr nh] at h
  have h' := P.continuous.continuousAt.tendsto.comp (h.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0))
  have sum := h'.add (tendsto_const_nhds (x:=P (J f s M)))
  simp only [map_zero,zero_add] at sum
  apply sum.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nz : x≠0 := hx
  simp only [Function.comp_apply,sub_zero,map_smul,map_sub,projectedTaylor M Mp f s P low]
  rw [←sub_sub,smul_sub,inv_smul_smul₀ (pow_ne_zero _ nz),sub_add_cancel]

theorem normalizedLimit {M : ℕ} (f : ℝ→F) (e : F→L[ℝ] ℝ) (v : F)
    (ep : e v≠0) (lim : Tendsto (fun x : ℝ=>(x^M)⁻¹ • f x) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun x=> (e (f x))⁻¹ • f x) (𝓝[≠] 0) (𝓝 ((e v)⁻¹ • v)) := by
  have h := ((e.continuous.continuousAt.tendsto.comp lim).inv₀ ep).smul lim
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nz : x^M≠0 := pow_ne_zero _ (show x≠0 from hx)
  simp only [Function.comp_apply,map_smul,smul_eq_mul,mul_inv_rev,inv_inv,smul_smul]
  rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]

end ClusterBanachTaylor