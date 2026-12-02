import CubicCriticalExpose
import ClusterRemoteTools
open Set MeasureTheory Filter Topology
noncomputable section
namespace CubicCriticalPhysical
open CubicCritical CubicCriticalExpose

def reading (μ : Measure ℝ) (j : ℕ) := ∫y,y^j ∂μ
def risk (l : ℝ) (μ : Measure ℝ) :=
  (reading μ 1)^2+(reading μ 2-reading μ 3/l)^2+(reading μ 3)^2

theorem score (μ : Measure ℝ) [IsProbabilityMeasure μ] {L U : ℝ} (sp : ∀ᵐy ∂μ,y∈Icc L U)
    (a b c : ℝ) : (∫y,CubicContact.poly a b c y ∂μ)=a*reading μ 1+b*reading μ 2+c*reading μ 3 := by
  have it (j : ℕ) : Integrable (fun y : ℝ=>y^j) μ := CubicIdent.integrable_on (continuous_id.pow j) μ sp
  have it1 : Integrable (fun y : ℝ=>a*y) μ := by simpa using (it 1).const_mul a
  have it2 := (it 2).const_mul b
  have it3 := (it 3).const_mul c
  have t12 : Integrable (fun y : ℝ=>a*y+b*y^2) μ := it1.add it2
  unfold CubicContact.poly reading
  rw [integral_add t12 it3,integral_add it1 it2]
  simp only [pow_one,integral_const_mul]
  rw [integral_const_mul a (fun y : ℝ=>y)]

theorem certificate {l t h s p L U : ℝ} (tu : 0<t) (t1 : t<1)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (sm : ∀ᵐy ∂μ,y∈Icc L U) (sn : ∀ᵐy ∂ν,y∈Icc L U) (nv : t≤ν.real {h})
    (mom : ∀f : ℝ→ℝ,(∫y,f y ∂μ)=t*f h+(1-t-p)*f s+p*f l) :
    let a := reading μ 1
    let b := reading μ 2-reading μ 3/l
    let c := reading μ 3-b/l
    let f := CubicContact.poly a b c
    (∀y∈Icc L U,f s≤f y) → f l=f s → risk l μ≤risk l ν := by
  intro a b c f low eql
  have cf : Continuous f := by unfold f CubicContact.poly;fun_prop
  obtain ⟨κ,pr,ss,_,irr⟩ := CubicIdent.residual cf tu t1 sn nv
  letI := pr
  have ff : Integrable (CubicFinite.mix f t h) κ :=
    CubicIdent.integrable_on (continuous_const.add (cf.const_smul _)) κ ss
  have point : ∀ᵐy ∂κ, t*f h+(1-t)*f s ≤ CubicFinite.mix f t h y := ss.mono
    (fun y sy=>add_le_add_left (mul_le_mul_of_nonneg_left (low y sy) (sub_pos.mpr t1).le) _)
  have integral := integral_mono_ae (integrable_const _) ff point
  rw [integral_const,measureReal_univ_eq_one,one_smul,←irr] at integral
  have scoreμ : (∫y,f y ∂μ)=t*f h+(1-t)*f s := by rw [mom,eql];ring
  rw [←scoreμ,show f=CubicContact.poly a b c by rfl,score μ sm,score ν sn] at integral
  have diff := sub_nonneg.mpr integral
  calc
    _ ≤ risk l μ+((reading ν 1-reading μ 1)^2+((reading ν 2-reading ν 3/l)-b)^2+(reading ν 3-reading μ 3)^2)+
        2*((a*reading ν 1+b*reading ν 2+c*reading ν 3)-(a*reading μ 1+b*reading μ 2+c*reading μ 3)) := by
      exact (le_add_of_nonneg_right (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) diff))
    _ = _ := by dsimp [risk,c,b,a];ring

/-- The physical critical endpoint effect. The extremizer lives on the compact
survival interval; its endpoint mass is an actual singleton probability. -/
theorem active {t β l : ℝ} (tp : 0<t) (la : t<1) (odds : (1-t)*β=t)
    (ends : l=-(1:ℝ)/2 ∨ l=1/2) :
    ∃C : ℝ,0<C ∧ ∀ᶠh : ℝ in 𝓝 0, l*h<0 →
      ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐy ∂μ,y∈Icc (-(1:ℝ)/2) (1/2)) ∧
      t≤μ.real {h} ∧ 0<μ.real {l} ∧ |μ.real {l}-leading β l*h^3|≤C*|h|^4 ∧
      ∀ν : Measure ℝ,IsProbabilityMeasure ν → (∀ᵐy ∂ν,y∈Icc (-(1:ℝ)/2) (1/2)) →
         t≤ν.real {h} → risk l μ≤risk l ν := by
  classical
  obtain ⟨C,cp,next⟩ := CubicCriticalExpose.active tp la odds ends
  refine ⟨C,cp,?_⟩
  filter_upwards [next,Ioo_mem_nhds (show -(1:ℝ)/2<0 by norm_num) (show (0:ℝ)<1/2 by norm_num)] with h n hh
  intro side
  obtain ⟨x,p,pp,ps,small,err,loc,eql,pv⟩ := n side
  let s := h*S β h x
  let q := P t β l h x
  let J := Icc (-(1:ℝ)/2) (1/2)
  have interior : s∈Ioo (-(1:ℝ)/2) (1/2) := by simpa [s,neg_div] using abs_lt.mp small
  have nodes : ∀i : Fin 3,(![h,s,l] i)∈J := by
    intro i;fin_cases i
    · exact ⟨hh.1.le,hh.2.le⟩
    · exact ⟨interior.1.le,interior.2.le⟩
    · rcases ends with e|e <;> simp [e,J] <;> norm_num
  have weights : ∀i : Fin 3,0≤(![t,1-t-p,p] i) := by intro i;fin_cases i;exact tp.le;exact sub_nonneg.mpr ps.le;exact pp.le
  obtain ⟨μ,prob,sup,_,anchor,fint⟩ := ClusterRemoteTools.finiteLaw ![h,s,l] ![t,1-t-p,p] (0:Fin 3) weights
    (by rw [Fin.sum_univ_three];simp;ring) (-(1:ℝ)/2) (fun i=>(nodes i).1)
  letI := prob
  have su : ∀ᵐy ∂μ,y∈J := sup.mono (fun _ ⟨i,eq⟩=>eq ▸ nodes i)
  have table (f : ℝ→ℝ) : (∫y,f y ∂μ)=t*f h+(1-t-p)*f s+p*f l := by
    simpa [Fin.sum_univ_three,add_assoc] using fint f
  have hl : h≠l := by rcases ends with e|e <;> rw [e] <;> first | exact hh.1.ne' | exact hh.2.ne
  have sl : s≠l := by rcases ends with e|e <;> rw [e] <;> first | exact interior.1.ne' | exact interior.2.ne
  have atom : μ.real {l}=p := by
    have atL := table (({l}:Set ℝ).indicator (fun _=>(1:ℝ)))
    simpa [integral_indicator_const _ (measurableSet_singleton _),hl,sl] using atL
  refine ⟨μ,prob,su,anchor,atom ▸ pp,atom ▸ err,?_⟩
  intro ν pr ss av
  letI := pr
  have eval (j : ℕ) : reading μ j=m j t β l h x q := by
    rw [reading,table,pv];rfl
  apply certificate tp la μ ν su ss av table
  · simpa only [eval,witnessPotential,s,q] using loc
  · simpa only [eval,witnessPotential,s,q] using eql

end CubicCriticalPhysical
#print axioms CubicCriticalPhysical.active

