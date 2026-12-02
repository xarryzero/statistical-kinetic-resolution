import KernelDistance
import ClusterMassInverse

/-! Inversion of the all-law C^M distance in the original arbitrary norm.
The curvature modulus can be chosen as the actual sup oscillation. -/
open Set Finset Filter MeasureTheory KernelDesign KernelMeasurement ClusterCardinal ClusterMassInverse
open scoped Topology BigOperators
noncomputable section
namespace ClusterKernelInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def envelope {r : ℕ} (Y : ℝ→E) (D : Set ℝ) (x w : Fin r→ℝ) (z η : ℝ) :=
  sSup {a : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ,s∈D) ∧
    ‖lawGap Y x w μ‖≤η ∧ a=μ.real {z}}

theorem chart {r n : ℕ} (hr : 0<r) (W : (Fin n→ℝ)≃L[ℝ] E)
    (Y F : ℝ→E) (D K U : Set ℝ) (dmeas : MeasurableSet D) (dn : D∈𝓝 (0:ℝ))
    (kc : IsCompact K) (k0 : 0∈K) (cf : ContinuousOn F K) (cy : ContinuousOn Y D)
    (ou : IsOpen U) (cv : Convex ℝ U) (u0 : 0∈U) (reg : ContDiffOn ℝ (2*r) Y U) (localEq : EqOn F Y U)
    (φ : ℝ→ℝ) (dense : closure (φ '' D)=K) (val : ∀x∈D,Y x=F (φ x))
    (esc : ∀ρ : ℝ,0<ρ → ∃d : ℝ,0<d ∧ ∀x∈D,|φ x|<d → |x|<ρ)
    (ind : LinearIndependent ℝ (fun j : Fin (2*r)=>B Y U (j.val+1)))
    (u : E→L[ℝ]ℝ) (ul : ∀j,0<j → j<2*r → u (B Y U j)=0) (up : 0<u (B Y U (2*r)))
    (positive : ∀y∈K,y≠0 → 0<u (F y-F 0)) (lo hi : ℝ) (lp : 0<lo) (lh : lo≤hi) :
    let γ:=ClusterKernelPlan.gamma (2*r) (B Y U) F K
    ∃ R C h : ℝ,1≤R ∧ 0<C ∧ 0<h ∧ ∀(x w : Fin r→ℝ)(z H ξ : ℝ),
      Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 →
      (∀i,|x i|≤H) → |z|≤H → 0<H → lo≤ξ → ξ≤hi →
      ∀ε : ℝ,0≤ε → H+ε≤h → (∀y,|y|≤R*H→‖A Y U (2*r) y-A Y U (2*r) 0‖≤ε) →
      |envelope Y D x w z (γ*gapScale x w z*ξ)/massScale x w z-profile ξ|≤C*(H+ε) := by
  let g:=ClusterKernelPlan.gamma (2*r) (B Y U) F K
  have hip := lp.trans_le lh
  obtain ⟨gp,m,R,L,h,_,R1,Lp,hp,both⟩ := KernelDistance.chart hr W Y F D K U dmeas dn kc k0 cf cy ou cv u0 reg localEq
    φ dense val esc ind u ul up positive (lo/2) (2*hi) (by positivity) (by linarith)
  change 0<g at gp
  let C := (1+2*hi*L)/g
  have Cp : 0<C := by dsimp [C];positivity
  have Cg : C*g=1+2*hi*L := div_mul_cancel₀ _ gp.ne'
  refine ⟨R,C,min h (lo/(2*C)),R1,Cp,lt_min hp (by positivity),?_⟩
  intro x w z H ξ hx hz hw ws rx rz HP lx xh ε ep small mod
  let e := H+ε
  have eP : 0<e := add_pos_of_pos_of_nonneg HP ep
  have hH : H≤h := (le_add_of_nonneg_right ep).trans (small.trans (min_le_left ..))
  have err : C*e≤lo/2 := by
    have v := (le_div_iff₀ (show 0<2*C by positivity)).mp (small.trans (min_le_right ..))
    dsimp only [e];linarith
  let s := ξ-C*e
  let t := ξ+C*e
  have LB : lo/2≤s := by dsimp [s];linarith
  have UB : t≤2*hi := by dsimp [t];linarith
  have sx : s≤ξ := by dsimp [s];nlinarith only [mul_pos Cp eP]
  have xt : ξ≤t := by dsimp [t];nlinarith only [mul_pos Cp eP]
  have sp : 0<s := (by positivity:0<lo/2).trans_le LB
  have tp : 0<t := (lp.trans_le lx).trans_le xt
  let d := gapScale x w z
  let a := massScale x w z
  have dp : 0<d := harmonic_positive hr hx hz hw
  have ap : 0<a := by by_contra! bad; have drop : d≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) bad;linarith
  have ltS : s*(g+L*e) ≤ g*ξ := by
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((sx.trans xt).trans UB) Lp.le) eP.le
    have eq := congrArg (fun t:ℝ=>t*e) Cg
    dsimp [s] at *;linarith only [bound,eq,eP]
  have ltT : g*ξ<t*(g-L*e) := by
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right UB Lp.le) eP.le
    have eq := congrArg (fun t:ℝ=>t*e) Cg
    dsimp [t] at *;linarith only [bound,eq,eP]
  obtain ⟨μ,sites,pr,supp,phy,_,_,_,ma,hS⟩ := both x w z H s hx hz hw ws rx rz HP hH LB ((sx.trans xt).trans UB)
  obtain ⟨_,_,_,_,_,_,_,_,_,hT⟩ := both x w z H t hx hz hw ws rx rz HP hH (LB.trans (sx.trans xt)) UB
  let choices := {v : ℝ | ∃ ν : Measure ℝ,IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν,y∈D) ∧ ‖lawGap Y x w ν‖≤g*d*ξ ∧ v=ν.real {z}}
  have ach := (hS ε ep mod).2
  change ‖lawGap Y x w μ‖≤d*s*(g+L*e) at ach
  have member : μ.real {z}∈choices := ⟨μ,pr,supp.mono (fun _ ⟨j,eq⟩=>eq ▸ phy j),
    ach.trans (by nlinarith only [mul_le_mul_of_nonneg_right ltS dp.le]),rfl⟩
  have bd : BddAbove choices := by refine ⟨1,?_⟩;rintro _ ⟨ν,p,_,_,rfl⟩;letI:=p;exact measureReal_le_one
  have aLow := ma.trans (le_csSup bd member)
  let V := KernelDistance.values Y D x w z (a*profile t)
  have sup : BddBelow V := by refine ⟨0,?_⟩;rintro _ ⟨_,_,_,_,rfl⟩;exact norm_nonneg _
  have low := (abs_le.mp (hT ε ep mod).1).1
  change -(L*e)≤sInf V/(d*t)-g at low
  have cmp : (g-L*e)*(d*t)≤sInf V := (le_div_iff₀ (mul_pos dp tp)).mp (by linarith only [low])
  have high : sSup choices≤a*profile t := by
    apply csSup_le ⟨_,member⟩
    rintro _ ⟨ν,p,hs,dist,rfl⟩
    apply le_of_not_gt
    intro over
    have mem : ‖lawGap Y x w ν‖∈V := ⟨ν,p,hs,over.le,rfl⟩
    nlinarith only [csInf_le sup mem,mul_lt_mul_of_pos_right ltT dp,cmp,dist]
  have LO := (le_div_iff₀ ap).mpr (by simpa only [a,mul_comm (massScale x w z)] using aLow)
  have HI := (div_le_iff₀ ap).mpr (by simpa only [mul_comm a] using high)
  change |sSup choices/a-profile ξ|≤C*e
  have li := profileLip sp.le sx
  have li' := profileLip (lp.trans_le lx).le xt
  apply abs_le.mpr
  constructor
  · calc -(C*e) = -(ξ-s) := by dsimp [s];ring
         _ ≤ -(profile ξ-profile s) := neg_le_neg li
         _ = profile s-profile ξ := neg_sub ..
         _ ≤ _ := sub_le_sub_right LO _
  · calc sSup choices/a-profile ξ ≤ profile t-profile ξ := sub_le_sub_right HI _
         _ ≤ t-ξ := li'
         _ = C*e := by dsimp [t];ring

end ClusterKernelInverse