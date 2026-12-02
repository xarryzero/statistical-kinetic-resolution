import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set Metric
namespace NormConeDual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Primal and dual attainment in a general norm, including complementarity. -/
theorem attained {T : Set E} (hc : IsClosed T) (hv : Convex ℝ T) (hz : 0 ∈ T)
    (scale : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ T, c • x ∈ T)
    (v : E) (outside : -v ∉ T) :
    ∃ (t : E) (b : E →L[ℝ] ℝ), t ∈ T ∧ 0 < infDist (-v) T ∧
      ‖v+t‖ = infDist (-v) T ∧ ‖b‖ = 1 ∧ b v = infDist (-v) T ∧
      b t = 0 ∧ (∀ x ∈ T, 0 ≤ b x) := by
  let d := infDist (-v) T
  have hd : 0 < d := (hc.not_mem_iff_infDist_pos ⟨_,hz⟩).mp outside
  obtain ⟨t,ht,he⟩ := hc.exists_infDist_eq_dist ⟨_,hz⟩ (-v)
  have he' : ‖v+t‖ = d := by
    dsimp [d]; rw [he, dist_eq_norm, show -v-t = -(v+t) by abel, norm_neg]
  obtain ⟨f,u,hball,hcone⟩ := geometric_hahn_banach_open (convex_ball (-v) d)
    isOpen_ball hv (Set.disjoint_left.mpr (fun x hx hxt =>
      (not_lt_of_ge (infDist_le_dist_of_mem hxt)) (by simpa [dist_comm] using hx : dist (-v) x < d)))
  have hu : u ≤ 0 := by simpa using hcone 0 hz
  have hcenter := hball (-v) (mem_ball_self hd)
  rw [map_neg] at hcenter
  have hfv : 0 < f v := by linarith
  have fn : f ≠ 0 := by intro hn; rw [hn] at hfv; exact (lt_irrefl (0 : ℝ)) hfv
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr fn
  have poscone (x) (hx : x ∈ T) : 0 ≤ f x := by
    by_contra! h
    let c := (1-u)/(-f x)
    have cp : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hcu := hcone _ (scale c cp x hx)
    rw [map_smul, smul_eq_mul] at hcu
    have ident : c * f x = u-1 := by dsimp [c]; field_simp [ne_of_lt h]; ring
    linarith
  have bound (x : E) (hx : ‖x‖ < 1) : d * f x ≤ u + f v := by
    have hb : -v + d • x ∈ ball (-v) d := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      nlinarith
    have h := hball _ hb
    rw [map_add,map_neg,map_smul,smul_eq_mul] at h
    linarith
  have op : ‖f‖ ≤ (u+f v)/d := by
    rw [← f.sSup_unit_ball_eq_norm]
    apply csSup_le ((nonempty_ball.mpr (by norm_num : (0:ℝ)<1)).image _)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff] at hx
    change ‖f x‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    have h1 := bound x hx
    have h2 := bound (-x) (by simpa using hx)
    rw [map_neg] at h2
    constructor
    · apply neg_le_of_neg_le; apply (le_div_iff₀ hd).mpr; linarith
    · apply (le_div_iff₀ hd).mpr; linarith
  let b := (‖f‖⁻¹) • f
  have bn : ‖b‖ = 1 := by
    calc
      ‖b‖ = ‖(‖f‖⁻¹ : ℝ)‖ * ‖f‖ := norm_smul (‖f‖⁻¹ : ℝ) f
      _ = 1 := by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf),inv_mul_cancel₀ hf.ne']
  have bv : d ≤ b v := by
    change d ≤ ‖f‖⁻¹ * f v
    rw [inv_mul_eq_div, le_div_iff₀ hf]
    have := (le_div_iff₀ hd).mp op
    linarith
  have bp (x) (hx : x ∈ T) : 0 ≤ b x := mul_nonneg (inv_nonneg.mpr hf.le) (poscone x hx)
  have hh := b.le_opNorm (v+t)
  rw [bn,one_mul,he',map_add,Real.norm_eq_abs] at hh
  have ht' := bp t ht
  have hsum := (le_abs_self (b v+b t)).trans hh
  exact ⟨t,b,ht,hd,he',bn,by linarith,by linarith,bp⟩

end NormConeDual
