import KernelPhysical
import KernelUpper
import ClusterBanachTaylor
open Set Finset Polynomial Filter KernelMoving
open scoped Topology BigOperators
noncomputable section
namespace KernelDesign
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem duals [FiniteDimensional ℝ E] {M} (v : Fin M→E) (li : LinearIndependent ℝ v) :
    ∃l : Fin M→(E→L[ℝ]ℝ), ∀i j,l j (v i)=(if i=j then 1 else 0) := by
  classical
  let A:=Fintype.linearCombination ℝ v
  have ai : Function.Injective A := linearIndependent_iff_injective_fintypeLinearCombination.mp li
  obtain ⟨B,eqn⟩:=A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ai)
  refine ⟨fun j=>(LinearMap.proj j |>.comp B).toContinuousLinearMap,?_⟩
  intro i j
  have idn:=LinearMap.congr_fun eqn (Pi.single i (1:ℝ))
  have hB : B (v i)=Pi.single i (1:ℝ) := by
    simpa only [A,LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul,LinearMap.id_coe,id_eq] using idn
  change B (v i) j=_
  rw [hB]; by_cases e:i=j
  · subst j; simp
  · simp [Pi.single_apply,e,Ne.symm e]

def A (Y : ℝ→E) (U : Set ℝ) (m : ℕ) := iteratedDerivWithin m Y U
def B (Y : ℝ→E) (U : Set ℝ) (m : ℕ) := ClusterBanachTaylor.J Y U m

def affine (Y : ℝ→E) (U : Set ℝ) (L : E→L[ℝ]ℝ) (a : ℝ) (m : ℕ) (x : ℝ) :=
  (if m=0 then a else 0)+L (A Y U m x)

theorem aff_value (Y : ℝ→E) (U : Set ℝ) (L : E→L[ℝ]ℝ) (a x : ℝ) :
    affine Y U L a 0 x=a+L (Y x) := by simp [affine,A]

theorem aff_top (Y : ℝ→E) (U : Set ℝ) (L : E→L[ℝ]ℝ) (a : ℝ) {m} (mp : 0<m) :
    affine Y U L a m 0/m.factorial=L (B Y U m) := by
  simp [affine,A,B,ClusterBanachTaylor.J,mp.ne',div_eq_inv_mul]

theorem aff_chain {M : ℕ} (Y : ℝ→E) (U : Set ℝ) (ou : IsOpen U) (reg : ContDiffOn ℝ M Y U)
    (R : ℝ) (ins : Icc (-R) R⊆U) (L : E→L[ℝ]ℝ) (a : ℝ) : chain M (affine Y U L a) R := by
  intro j hj x hx
  have xu:=ins hx
  have dd:=(contDiffOn_nat_iff_continuousOn_differentiableOn_deriv ou.uniqueDiffOn).mp reg |>.2 j hj x xu
  have hj1 : HasDerivAt (A Y U j) (A Y U (j+1) x) x := by
    unfold A
    rw [iteratedDerivWithin_succ,derivWithin_of_mem_nhds (ou.mem_nhds xu)]
    exact (dd.differentiableAt (ou.mem_nhds xu)).hasDerivAt
  simpa only [affine,Nat.succ_ne_zero,if_false,zero_add,Function.comp_def] using
    (L.hasFDerivAt.comp_hasDerivAt x hj1).const_add (if j=0 then a else 0)

theorem aff_cont {M : ℕ} (Y : ℝ→E) (U : Set ℝ) (ou : IsOpen U) (reg : ContDiffOn ℝ M Y U)
    (L : E→L[ℝ]ℝ) (a : ℝ) : ContinuousOn (affine Y U L a M) U :=
  continuousOn_const.add (L.continuous.comp_continuousOn
    (reg.continuousOn_iteratedDerivWithin le_rfl ou.uniqueDiffOn))

theorem aff_mod (Y : ℝ→E) (U : Set ℝ) (L : E→L[ℝ]ℝ) (a : ℝ) (m : ℕ) (y : ℝ) :
    |affine Y U L a m y-affine Y U L a m 0|≤‖L‖*‖A Y U m y-A Y U m 0‖ := by
  simp only [affine,add_sub_add_left_eq_sub,←map_sub]
  exact L.le_opNorm _

theorem dictionary [FiniteDimensional ℝ E] {M} (Y : ℝ→E) (U : Set ℝ)
    (li : LinearIndependent ℝ (fun i : Fin M=>B Y U (i.val+1))) :
    ∃ (l : Fin (M+1)→(E→L[ℝ]ℝ)) (c : Fin (M+1)→ℝ),
    KernelMoving.jet (fun j=>affine Y U (l j) (c j))=1 := by
  classical
  obtain ⟨e,ev⟩:=duals _ li
  let l : Fin (M+1)→(E→L[ℝ]ℝ):=Fin.cons (0:E→L[ℝ]ℝ) e
  let c : Fin (M+1)→ℝ:=Fin.cons 1 (fun j=> -e j (Y 0))
  refine ⟨l,c,?_⟩
  ext i j
  refine Fin.cases ?_ (fun ii=>?_) i
  · refine Fin.cases ?_ (fun jj=>?_) j <;> simp [KernelMoving.jet,aff_value,l,c,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
  · rw [KernelMoving.jet,Fin.val_succ,aff_top Y U _ _ (by omega)]
    refine Fin.cases ?_ (fun jj=>?_) j
    · simp [l,Matrix.one_apply]
    · simpa [l,Matrix.one_apply] using ev ii jj

end KernelDesign