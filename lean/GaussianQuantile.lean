import GaussianCoordinates
open Set Filter MeasureTheory ProbabilityTheory GaussianDecision GaussianThreshold GaussianCoordinates
open scoped Topology
noncomputable section
namespace GaussianQuantile

private def T := along (n:=0) (shifted 0)

theorem positive_side (x : ℝ) : prob T.p (x,0) = Phi x := by
  rw [T,prob_reduce,along_nuisance,reject_shift,sub_zero]

theorem symmetry (x : ℝ) : Phi (-x)=1-Phi x := by
  have h := complement T (x,0)
  rw [positive_side,T,missed_reduce,along_nuisance,accept_shift,zero_sub] at h
  exact h

theorem continuous_phi : Continuous Phi := by
  have h : Continuous (fun x : ℝ => prob T.p (x,0)) :=
    (continuous_prob _ T.measurable T.bound).comp (continuous_id.prodMk continuous_const)
  simpa only [positive_side] using h

theorem upper_limit : Tendsto Phi atTop (𝓝 1) := by
  have h := tendsto_measure_Iic_atTop (gaussianReal 0 1)
  rw [measure_univ] at h
  simpa only [Phi,measureReal_def,Function.comp_def,ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

theorem unique_quantile (α : ℝ) (hp : 0<α) (h1 : α<1) : ∃! z : ℝ, Phi z=α := by
  obtain ⟨a,ha⟩ := (upper_limit.eventually (lt_mem_nhds (show 1-α<1 by linarith))).exists
  obtain ⟨b,hb⟩ := (upper_limit.eventually (lt_mem_nhds h1)).exists
  have lb : Phi (-a)≤α := by rw [symmetry]; linarith
  obtain ⟨z,hz⟩ := intermediate_value_univ (-a) b continuous_phi (show α∈Icc _ _ from ⟨lb,hb.le⟩)
  exact ⟨z,hz,fun y hy => strict_cdf.injective (hy.trans hz.symm)⟩

def quantile (α : ℝ) := if h : 0<α ∧ α<1 then (unique_quantile α h.1 h.2).choose else 0

theorem quantile_value {α : ℝ} (hp : 0<α) (h1 : α<1) : Phi (quantile α)=α := by
  rw [quantile,dif_pos ⟨hp,h1⟩]
  exact (unique_quantile α hp h1).choose_spec.1

theorem target_pair {α β : ℝ} (ap : 0<α) (bp : 0<β) (sum : α+β<1) :
    let x := quantile (1-α)
    let y := quantile (1-β)
    Phi (-x)=α ∧ Phi (-y)=β ∧ 0<x+y := by
  dsimp only
  have hx := quantile_value (α:=1-α) (by linarith) (by linarith)
  have hy := quantile_value (α:=1-β) (by linarith) (by linarith)
  have H : Phi (-(quantile (1-α)))=α := by rw [symmetry,hx];ring
  have J : Phi (-(quantile (1-β)))=β := by rw [symmetry,hy];ring
  refine ⟨H,J,?_⟩
  have hh : Phi (-(quantile (1-α))) < Phi (quantile (1-β)) := by rw [H,hy];linarith
  have k := strict_cdf.lt_iff_lt.mp hh
  linarith
end GaussianQuantile