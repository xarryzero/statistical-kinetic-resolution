import ClusterLocalUpper
import ClusterBarrier
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Finset Set MeasureTheory ClusterCardinal ClusterReadings
open scoped BigOperators
noncomputable section
namespace ClusterRemoteTools

theorem smallGap {r : ℕ} (hr : 0<r) (x w : Fin r→ℝ) (z H : ℝ) (hx : Function.Injective x)
    (hz : ∀i,z≠x i) (hw : ∀i,0<w i) (ws : ∑i,w i=1)
    (rx : ∀i,|x i|≤H) (rz : |z|≤H) (sm : 2*H≤1) :
    gapScale x w z ≤ 2*H := by
  let i : Fin r := ⟨0,hr⟩
  have wi : w i≤1 := (single_le_sum (fun j _ => (hw j).le) (mem_univ i)).trans_eq ws
  have dx (j k : Fin r) : |x j-x k|≤1 := (abs_sub ..).trans (by linarith only [rx j,rx k,sm])
  have sl : |ClusterCardinal.slope x i|≤1 := by
    unfold ClusterCardinal.slope
    rw [abs_prod]
    apply prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => dx i j)
  have sl2 : (ClusterCardinal.slope x i)^2≤1 := (sq_le_one_iff_abs_le_one _).mpr sl
  have sep : |z-x i|≤2*H := (abs_sub ..).trans (by linarith only [rz,rx i])
  have sep2 : (z-x i)^2≤2*H := by
    calc
      _ = |z-x i|^2 := (sq_abs _).symm
      _ ≤ |z-x i| := by nlinarith only [mul_le_mul_of_nonneg_left (sep.trans sm) (abs_nonneg (z-x i))]
      _ ≤ _ := sep
  have st := (div_le_iff₀ (mul_pos (hw i) (sq_pos_of_ne_zero (slope_ne_zero hx i)))).mp (coupling_square_le hr hx hz hw i)
  apply st.trans
  have ww : w i*(ClusterCardinal.slope x i)^2≤1 := by simpa using mul_le_mul wi sl2 (sq_nonneg _) zero_le_one
  exact (mul_le_of_le_one_right (sq_nonneg _) ww).trans sep2

theorem compensatedOdds (β τ : ℝ) (bp : 0<β) (tn : 0≤τ) (tiny : (1+β)*τ≤1/2) :
    let η := β / (1-(1+β)*τ)
    β≤η ∧ η≤2*β ∧ 0≤1-τ ∧ (1-τ)*profile η=profile β ∧
      |(1-τ)*η-β|≤2*β^2*τ := by
  let p := 1-(1+β)*τ
  have p1 : p≤1 := by dsimp [p]; nlinarith only [mul_nonneg (by linarith : 0≤1+β) tn]
  have ph : 1/2≤p := by dsimp [p]; linarith
  have pp : 0<p := (by norm_num : (0:ℝ)<1/2).trans_le ph
  have tr : 0<1-τ := by nlinarith only [tiny,mul_nonneg bp.le tn]
  change β≤β/p ∧ β/p≤2*β ∧ _ ∧ _ ∧ _
  refine ⟨(le_div_iff₀ pp).2 (mul_le_of_le_one_right bp.le p1), (div_le_iff₀ pp).2
    (calc
      β = (2*β)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ph (by positivity)),tr.le,?_,?_⟩
  · have pb : 0 < 1+β/p := by positivity
    unfold profile
    field_simp [pp.ne',(by linarith : (1+β)≠0),pb.ne']
    ring
  · have diff : (1-τ)*(β/p)-β=β^2*τ/p := by
      field_simp; dsimp [p]; ring
    rw [diff,abs_of_nonneg (by positivity : 0≤β^2*τ/p)]
    apply (div_le_iff₀ pp).mpr
    calc
      _ = (2*β^2*τ)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ph (by positivity)

theorem referenceNear {r n : ℕ} (a g : Fin n→ℝ) :
    ∃ B h : ℝ,0<B ∧ 0<h ∧ ∀ (H : ℝ), 0≤H → H≤h →
    ∀ (x w : Fin r→ℝ), (∀i,0≤w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    ∀k,|lawEval w x (fun s => g k*Real.exp (a k*s))-g k| ≤ B*H := by
  let A := 1+∑j,|a j|
  let B := 1+∑j,2*|g j| * |a j|
  have ap : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  refine ⟨B,1/A,bp,one_div_pos.mpr ap,?_⟩
  intro H hp hs x w hw ws rx k
  have sm := (le_div_iff₀ ap).mp hs
  have ka : |a k|≤A := (single_le_sum (fun j _ => abs_nonneg (a j)) (mem_univ k)).trans (by dsimp [A]; linarith)
  have kb : 2*|g k| * |a k|≤B := (single_le_sum (fun j _ => show 0≤2*|g j| * |a j| by positivity) (mem_univ k)).trans (by dsimp [B]; linarith)
  have eqn : lawEval w x (fun s => g k*Real.exp (a k*s))-g k = ∑i,w i*g k*(Real.exp (a k*x i)-1) := by
    unfold lawEval
    simp only [mul_sub,mul_one,sum_sub_distrib,←sum_mul,ws,one_mul,mul_assoc]
  rw [eqn]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑i,w i*(B*H) := by
      apply sum_le_sum
      intro i _
      have xx := abs_mul (a k) (x i)
      have ex := Real.abs_exp_sub_one_le (show |a k*x i|≤1 by
        rw [xx]; exact (mul_le_mul ka (rx i) (abs_nonneg _) ap.le).trans (by linarith only [sm]))
      rw [xx] at ex
      simp only [abs_mul,abs_of_nonneg (hw i)]
      have kd := mul_le_mul_of_nonneg_right kb hp
      have ad := mul_le_mul_of_nonneg_left (rx i) (show 0≤2*|g k| * |a k| by positivity)
      have ed := mul_le_mul_of_nonneg_left ex (abs_nonneg (g k))
      have hh : |g k| * |Real.exp (a k*x i)-1|≤B*H := by nlinarith only [kd,ad,ed]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (hw i)
    _ = _ := by rw [←sum_mul,ws,one_mul]

/-- A finite physical probability law from arbitrary nonnegative weights.
Repeated nodes are allowed and add mass at the query. -/
theorem finiteLaw {ι : Type*} [Fintype ι] (y p : ι→ℝ) (a : ι)
    (pn : ∀i,0≤p i) (ms : ∑i,p i=1) (l : ℝ) (ys : ∀i,l≤y i) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, s∈Set.range y) ∧
    (∀ᵐ s ∂μ,l≤s) ∧ p a≤μ.real {y a} ∧
    ∀ f : ℝ→ℝ, (∫s,f s ∂μ)=∑i,p i*f (y i) := by
  classical
  let q := fun i => ENNReal.ofReal (p i)
  let μ : Measure ℝ := ∑i,q i • Measure.dirac (y i)
  have prob : IsProbabilityMeasure μ := by
    constructor
    have wsum : ∑i,q i=1 := by simp [q,←ENNReal.ofReal_sum_of_nonneg (fun i _ => pn i),ms]
    simpa [μ,Measure.finset_sum_apply,Measure.smul_apply] using wsum
  have sset : MeasurableSet (Set.range y) := (Set.finite_range y).measurableSet
  have sup : ∀ᵐ s ∂μ,s∈Set.range y := by
    rw [ae_iff]
    simp [μ,Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply' _ sset.compl,
      show {s | s∉Set.range y}=(Set.range y)ᶜ by rfl]
  refine ⟨μ,prob,sup,sup.mono (fun _ ⟨i,eqn⟩ => eqn ▸ ys i),?_,?_⟩
  · haveI := prob
    rw [measureReal_def]
    have el : q a ≤ μ {y a} := by
      rw [show μ=∑i,q i • Measure.dirac (y i) by rfl,Measure.finset_sum_apply]
      have h := single_le_sum (s:=univ) (fun i _ => zero_le ((q i • Measure.dirac (y i)) ({y a}:Set ℝ))) (mem_univ a)
      simpa only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton _),mul_one] using h
    simpa [q,ENNReal.toReal_ofReal (pn a)] using ENNReal.toReal_mono (measure_ne_top _ _) el
  · intro f
    dsimp only [μ]
    rw [integral_finset_sum_measure (fun i _ => integrable_dirac.smul_measure (c:=q i) ENNReal.ofReal_ne_top)]
    simp [q,integral_smul_measure,ENNReal.toReal_ofReal (pn _)]

end ClusterRemoteTools