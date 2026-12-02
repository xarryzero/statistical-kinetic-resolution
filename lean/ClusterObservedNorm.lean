import ClusterIntegratedLower
import ClusterRemoteUpper

/-! The measured witness inequality implies an inequality for the actual norm
of the whitened vector of physical Laplace-mean differences. -/
open Finset Set MeasureTheory ClusterJets ClusterBarrier ClusterGlobalLower
open ClusterCardinal ClusterReadings
open scoped BigOperators
noncomputable section
namespace ClusterObservedNorm

def reading {n r : ℕ} (a : Fin n→ℝ) (x w : Fin r→ℝ) (μ : Measure ℝ) (k : Fin n) :=
  (∫y,Real.exp (a k*y) ∂μ)-lawEval w x (fun y=>Real.exp (a k*y))

def extend {n : ℕ} (v : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.cons 0 v

def pairing {n : ℕ} (c m : Fin n→ℝ) := ∑i,c i*m i

theorem pairingBound {n : ℕ} (c m : Fin n→ℝ) :
    |pairing c m|≤(∑i,|c i|)*‖m‖ := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm m i

theorem extendBound {n m : ℕ} (c : Fin m→ℝ) (ind : Fin m→Fin (n+1)) (x : Fin n→ℝ) :
    |pairing c (fun j=>extend x (ind j))| ≤ ((m:ℝ)*‖c‖)*‖x‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑_ : Fin m,‖c‖*‖x‖ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have ci : |c i|≤‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i
      have xi (j : Fin (n+1)) : |extend x j|≤‖x‖ := by
        refine Fin.cases ?_ (fun k=>?_) j
        · simp [extend]
        · simpa [extend,Real.norm_eq_abs] using norm_le_pi_norm x k
      exact mul_le_mul ci (xi _) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem extendedPair {n : ℕ} (c : Fin (n+1)→ℝ) (x : Fin n→ℝ) :
    pairing c (extend x)=pairing (fun i=>c i.succ) x := by simp [pairing,extend,Fin.sum_univ_succ]

theorem integralLinear {n r : ℕ} (a c : Fin n→ℝ) (an : ∀j,a j≤0) (l : ℝ)
    (x w : Fin r→ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : ∀ᵐ y ∂μ,l≤y) :
    (∫y, expJet a c 0 y ∂μ)-lawEval w x (expJet a c 0) = pairing c (reading a x w μ) := by
  have it (i) : Integrable (fun y=>Real.exp (a i*y)) μ := by
    apply Integrable.mono' (integrable_const (Real.exp (a i*l))) (show Continuous (fun y : ℝ => Real.exp (a i*y)) by fun_prop).aestronglyMeasurable
    filter_upwards [supp] with y hy
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (an i))
  simp only [expJet,pow_zero,one_mul,lawEval,pairing,reading,mul_sub,sum_sub_distrib]
  rw [integral_finset_sum _ (fun i _ => (it i).const_mul (c i))]
  simp only [integral_const_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

theorem extendedRead {n r : ℕ} (a : Fin n→ℝ) (x w : Fin r→ℝ) (ws : ∑i,w i=1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    reading (extend a) x w μ=extend (reading a x w μ) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp [reading,extend,lawEval,ws]

/-- Actual arbitrary-norm lower bound, measured after any invertible whitening.
The constant term of the exponential witness drops out by mass conservation.
The c-normalization is exactly its unit-ball dual bound. -/
theorem physicalNormLower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (hr : 0<r) (a : Fin n→ℝ) (an : ∀i,a i≤0)
    (c e : Fin (n+1)→ℝ) (ind : Fin (2*r+1)→Fin (n+1))
    (si : Function.Injective (fun j=>extend a (ind j)))
    (W : (Fin n→ℝ) ≃L[ℝ] E) (unit : ∀m : Fin n→ℝ, pairing c (extend m)≤‖W m‖)
    (l hi : ℝ) (hip : 0<hi) (cj : ∀j<2*r,expJet (extend a) c j 0=0)
    (ej : ∀j<2*r,expJet (extend a) e j 0=0)
    (tc : 0<top (r:=r) (extend a) c) (te : 0<top (r:=r) (extend a) e)
    (global : ∀x,l≤x → 0≤expJet (extend a) c 0 x)
    (margin : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀x,l≤x → ρ≤|x|→m≤expJet (extend a) e 0 x) :
    ∃ K h : ℝ,0<K ∧ 0<h ∧ ∀ (x w : Fin r→ℝ)(z H β : ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    |z|≤H → l≤z → 0<H → H≤h → 0<β → β≤hi →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ,l≤y) →
      massScale x w z*profile β≤μ.real {z} →
      (gapScale x w z*β)*(top (r:=r) (extend a) c - K*H) ≤ ‖W (reading a x w μ)‖ := by
  classical
  let s := fun j => extend a (ind j)
  have en (j : Fin (n+1)) : extend a j≤0 := by
    refine Fin.cases (by simp [extend]) (fun i => by simpa [extend] using an i) j
  have sn (j) : s j≤0 := en _
  obtain ⟨F,C,h,fp,cp,hp,lower⟩ := ClusterIntegratedLower.uniformIntegratedBarrier hr (extend a) c e en
    s si sn l hi hip cj ej tc te global margin
  let m := ((2*r+1:ℕ):ℝ)
  let B := ∑ i : Fin n,|e i.succ|
  let L := ‖(W.symm : E→L[ℝ](Fin n→ℝ))‖
  let Γ := top (r:=r) (extend a) c
  let P := (m*C+F*(B+m*C))*L
  let K := C+P*Γ
  have mn : 0≤m := by dsimp [m]; positivity
  have bn : 0≤B := sum_nonneg (fun j _ => abs_nonneg _)
  have ln : 0≤L := norm_nonneg _
  have pn : 0≤P := by dsimp only [P]; positivity
  have gn : 0<Γ := tc
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨K,min h 1,kp,lt_min hp zero_lt_one,?_⟩
  intro x w z H β hx hz hw ws rx rz lz hH hs bp ub μ prob supp mass
  have hs1 := hs.trans (min_le_right _ _)
  obtain ⟨b,d,bb,db,low⟩ := lower x w z H β hx hz hw ws rx rz lz hH (hs.trans (min_le_left _ _)) bp ub
  let X := reading a x w μ
  let Xs := fun j => extend X (ind j)
  have Xe : reading (extend a) x w μ=extend X := extendedRead a x w ws μ
  have Xse : reading s x w μ=Xs := funext (fun j => congrFun Xe (ind j))
  let U := ‖W X‖
  have un : 0≤U := norm_nonneg _
  have xl : ‖X‖≤L*U := by simpa [L,U] using W.symm.toContinuousLinearMap.le_opNorm (W X)
  have X0 := integralLinear (extend a) c en l x w μ supp
  have X1 := integralLinear (extend a) e en l x w μ supp
  have X2 := integralLinear s b sn l x w μ supp
  have X3 := integralLinear s d sn l x w μ supp
  rw [Xe] at X0 X1
  rw [Xse] at X2 X3
  have integ1 := ClusterIntegratedLower.expIntegrable (extend a) c en l μ supp
  have integ2 := ClusterIntegratedLower.expIntegrable (extend a) e en l μ supp
  have integ3 := ClusterIntegratedLower.expIntegrable s b sn l μ supp
  have integ4 := ClusterIntegratedLower.expIntegrable s d sn l μ supp
  have add (f g : ℝ→ℝ) : lawEval w x (fun y=>f y+g y)=lawEval w x f+lawEval w x g := by
    simp [lawEval,mul_add,sum_add_distrib]
  have smul (t : ℝ) (f : ℝ→ℝ) : lawEval w x (fun y=>t*f y)=t*lawEval w x f := by
    simp only [lawEval,mul_sum]; exact sum_congr rfl (fun j _=>by ring)
  have calcInt : (∫y, curve (extend a) c s b y+F*H*curve (extend a) e s d y ∂μ)-
      lawEval w x (fun y=>curve (extend a) c s b y+F*H*curve (extend a) e s d y) =
      pairing c (extend X)+pairing b Xs+F*H*(pairing e (extend X)+pairing d Xs) := by
    unfold curve
    rw [integral_add (f:=fun y=>expJet (extend a) c 0 y+expJet s b 0 y)
      (g:=fun y=>F*H*(expJet (extend a) e 0 y+expJet s d 0 y)) (integ1.add integ3)
      ((integ2.add integ4).const_mul _),integral_const_mul,
      integral_add integ1 integ3,integral_add integ2 integ4,add,smul,add,add,←X0,←X1,←X2,←X3]
    ring
  have invD := low μ supp mass
  change gapScale x w z*β*(Γ-C*H)≤_ at invD
  rw [show (∫ y, curve (extend a) c s b y + F * H * curve (extend a) e s d y ∂μ) -
      ∑ i, w i * (curve (extend a) c s b (x i) + F * H * curve (extend a) e s d (x i)) = _ from calcInt] at invD
  have ubc : pairing c (extend X) ≤ U := unit X
  have err (v : Fin (2*r+1)→ℝ) (hvv : ‖v‖≤C*H) :
      pairing v Xs≤(m*C*H)*‖X‖ := by
    have t := (le_abs_self _).trans (extendBound v ind X)
    change pairing v Xs≤m*‖v‖*‖X‖ at t
    exact t.trans (by nlinarith only [mul_le_mul_of_nonneg_right hvv (mul_nonneg mn (norm_nonneg X))])
  have be := err b bb
  have de := err d db
  have ee : pairing e (extend X)≤B*‖X‖ := by
    rw [extendedPair]; exact (le_abs_self _).trans (pairingBound _ X)
  have epair : pairing e (extend X)+pairing d Xs≤(B+m*C)*‖X‖ := by
    nlinarith only [ee,de,mul_le_mul_of_nonneg_right hs1 (mul_nonneg (mul_nonneg mn cp.le) (norm_nonneg X))]
  have noise : gapScale x w z*β*(Γ-C*H) ≤ (1+P*H)*U := by
    apply invD.trans
    apply (add_le_add (add_le_add ubc be) (mul_le_mul_of_nonneg_left epair (mul_nonneg fp.le hH.le))).trans
    dsimp only [P]
    nlinarith only [mul_le_mul_of_nonneg_right xl
      (show 0 ≤ (m*C+F*(B+m*C))*H by positivity)]
  have gp := (harmonic_positive hr hx hz hw).le
  change gapScale x w z*β*(Γ-K*H)≤U
  apply (le_of_mul_le_mul_left (a:=1+P*H) (by
    apply le_trans _ noise
    have wt := mul_nonneg (mul_nonneg (mul_nonneg gp bp.le) (mul_nonneg pn kp.le)) (sq_nonneg H)
    dsimp only [K] at wt ⊢
    nlinarith only [wt])) (by positivity : 0<1+P*H)

end ClusterObservedNorm