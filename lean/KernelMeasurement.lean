import KernelGlobal
import ClusterIntegratedLower
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set Finset Polynomial MeasureTheory
open scoped BigOperators
noncomputable section
namespace KernelMeasurement
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lawGap {r} (Y : ℝ→E) (x w : Fin r→ℝ) (μ : Measure ℝ) := (∫y,Y y ∂μ)-∑i,w i • Y (x i)

theorem affineGap [CompleteSpace E] {r} (Y : ℝ→E) (x w : Fin r→ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (it : Integrable Y μ) (ws : ∑i,w i=1) (L : E→L[ℝ]ℝ) (a : ℝ) :
    (∫y,a+L (Y y) ∂μ)-∑i,w i*(a+L (Y (x i)))=L (lawGap Y x w μ) := by
  rw [integral_add (integrable_const a) (L.integrable_comp it),integral_const,L.integral_comp_comm it]
  simp only [measureReal_univ_eq_one,one_smul,lawGap,map_sub,map_sum,map_smul,smul_eq_mul,mul_add,sum_add_distrib,←sum_mul,ws,one_mul]
  ring

def linearSum {n} (b : Fin n→ℝ) (l : Fin n→(E→L[ℝ]ℝ)) : E→L[ℝ]ℝ := ∑i,b i • l i

theorem sum_bound {n} (b : Fin n→ℝ) (l : Fin n→(E→L[ℝ]ℝ)) :
    ‖linearSum b l‖≤‖b‖*(∑i,‖l i‖) := by
  apply (norm_sum_le ..).trans
  rw [mul_sum]
  exact sum_le_sum (fun i _=>(norm_smul_le (b i) (l i)).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm b i) (norm_nonneg _)))

theorem affine_rep {n} (Y : ℝ→E) (f : Fin n→ℕ→ℝ→ℝ) (g : ℕ→ℝ→ℝ) (af : Fin n→ℝ) (ag : ℝ)
    (lf : Fin n→(E→L[ℝ]ℝ)) (lg : E→L[ℝ]ℝ) (hf : ∀j y,f j 0 y=af j+lf j (Y y))
    (hg : ∀y,g 0 y=ag+lg (Y y)) (b : Fin n→ℝ) (y : ℝ) :
    KernelBarrier.moved f g b 0 y=(ag+∑j,b j*af j)+(lg+linearSum b lf) (Y y) := by
  classical
  simp only [KernelBarrier.moved,KernelMoving.sumF,hf,hg,mul_add,sum_add_distrib,linearSum,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem certificate_norm {n} (lf : Fin n→(E→L[ℝ]ℝ)) (lg lu : E→L[ℝ]ℝ)
    (lg1 : ‖lg‖≤1) (W K H : ℝ) (wp : 0<W) (kp : 0<K) (hp : 0<H) (h1 : H≤1)
    (b d : Fin n→ℝ) (hb : ‖b‖≤K*H) (hd : ‖d‖≤K*H) :
    ‖(lg+linearSum b lf)+(W*H) • (lu+linearSum d lf)‖ ≤
    1+(K*(∑j,‖lf j‖)+W*(‖lu‖+K*(∑j,‖lf j‖)))*H := by
  let S:=∑j,‖lf j‖
  have sn : 0≤S := sum_nonneg (fun _ _=>norm_nonneg _)
  have bc := (sum_bound b lf).trans (mul_le_mul_of_nonneg_right hb sn)
  have dc := (sum_bound d lf).trans (mul_le_mul_of_nonneg_right (hd.trans ((mul_le_mul_of_nonneg_left h1 kp.le).trans_eq (by ring))) sn)
  have k := norm_add_le (lg+linearSum b lf) ((W*H) • (lu+linearSum d lf))
  have k2:=k.trans (add_le_add_left (norm_smul_le (W*H) (lu+linearSum d lf)) _)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg wp.le hp.le)] at k2
  apply (k2.trans (add_le_add ((norm_add_le ..).trans (add_le_add lg1 bc))
    (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add le_rfl dc)) (mul_nonneg wp.le hp.le)))).trans_eq
  dsimp only [S]; ring
end KernelMeasurement