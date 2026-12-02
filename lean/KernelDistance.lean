import KernelCoordinates
open Set Finset Filter MeasureTheory KernelDesign KernelMeasurement KernelCoordinates
open ClusterCardinal
open scoped Topology BigOperators
noncomputable section
namespace KernelDistance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def values {r} (Y : ℝ→E) (D : Set ℝ) (x w : Fin r→ℝ) (z a : ℝ) : Set ℝ :=
  {v | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ,y∈D) ∧ a≤μ.real {z} ∧ v=‖lawGap Y x w μ‖}

/-- End-to-end C^(2r) physical statistical resolution in any finite-dimensional
data norm. The only scalar functional supplied by the experiment is the positive
escape witness. The quotient distance, exposing functional, lift, bounded number
of contacts, feasible law, nonnegative potential and two-sided modulus follow. -/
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
    0<γ ∧ ∃ (m : ℕ) (A' C h : ℝ),m≤n-2*r ∧ 1≤A' ∧ 0<C ∧ 0<h ∧
    ∀ (x w : Fin r→ℝ) (z H β : ℝ), Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) →
      (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → 0<H → H≤h → lo≤β → β≤hi →
    ∃ (μ : Measure ℝ) (sites : Fin (r+1)⊕Fin m→ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ y ∂μ,y∈Set.range sites) ∧ (∀j,sites j∈D) ∧ Function.Injective (fun j=>sites (Sum.inl j)) ∧
      (∃j,sites (Sum.inl j)=z) ∧ (∀j,|sites (Sum.inl j)|≤A'*H) ∧ massScale x w z*profile β≤μ.real {z} ∧
      ∀ω : ℝ,0≤ω → (∀y,|y|≤A'*H→‖A Y U (2*r) y-A Y U (2*r) 0‖≤ω) →
      |sInf (values Y D x w z (massScale x w z*profile β))/(gapScale x w z*β)-γ| ≤ C*(H+ω) ∧
      ‖lawGap Y x w μ‖≤gapScale x w z*β*(γ+C*(H+ω)) := by
  classical
  let M:=2*r
  let f:=raw W Y U
  let γ:=ClusterKernelPlan.gamma M (B Y U) F K
  have nh:=ou.mem_nhds u0
  obtain ⟨rad,rp,hball⟩:=Metric.mem_nhds_iff.mp (inter_mem nh dn)
  let R:=rad/2
  have Rp : 0<R := by dsimp [R]; positivity
  have rd (s : ℝ) (sq : |s|≤R) : s∈U∩D := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]; dsimp [R] at sq; linarith)
  have ins : Icc (-R) R⊆U := fun s sh=>(rd s (abs_le.mpr sh)).1
  have im : MapsTo φ D K := fun x xd=>dense ▸ subset_closure ⟨x,xd,rfl⟩
  have v0 : F 0=Y 0 := localEq u0
  have bj (j : ℕ) : B F U j=B Y U j := congrArg (fun z=>((j.factorial:ℝ)⁻¹) • z)
    (iteratedDerivWithin_congr (n:=j) localEq u0)
  have allB : B F U=B Y U := funext bj
  have jb : ClusterBanachTaylor.J F U=B Y U := allB
  have images:=ClusterCompactChart.image_eq W D K kc F cf φ dense (KernelUpper.curve f)
    (fun x xd=>(value W Y U x).trans (val x xd))
  obtain ⟨g,unit,gl,gnon,gm,gp,m,mc,s,p,v,s0,st,pw,apx,matchv⟩:=
    ClusterKernelPlan.design hr f W F K U D kc k0 cf cv nh (reg.congr localEq)
      (v0.trans (value W Y U 0).symm) (fun j _=>(bj j).trans (jets W Y U j))
      (by simpa only [jb] using ind) images u (by simpa only [jb] using ul)
      (by simpa only [jb] using up) positive
  change ∀j,0<j→j<M→g (B F U j)=0 at gl
  change g (B F U M)=ClusterKernelPlan.gamma M (B F U) F K at gm
  change 0<ClusterKernelPlan.gamma M (B F U) F K at gp
  change ‖W (KernelRemote.target f s p v)‖=ClusterKernelPlan.gamma M (B F U) F K at matchv
  rw [allB] at gl gm gp matchv
  change g (B Y U M)=γ at gm
  change 0<γ at gp
  change ‖W (KernelRemote.target f s p v)‖=γ at matchv
  have ep:=ClusterCompactChart.escape K D kc F cf φ im esc u positive
  have em : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀y∈D,ρ≤|y| → m≤u (Y y-Y 0) := by
    intro ρ rp
    obtain ⟨m,mp,mb⟩:=ep ρ rp
    exact ⟨m,mp,fun y yd ys=>by rw [val y yd,←v0]; exact mb y yd ys⟩
  obtain ⟨Z,Zp,Zb⟩:=KernelNaturalLower.compactBound kc cf
  obtain ⟨A₁,C₁,P,h₁,a₁,c₁,pn,h₁p,L⟩:=KernelNaturalLower.lower hr Y D U ou reg R Rp ins Z Zp
    (fun y yd=>by rw [val y yd]; exact Zb _ (im yd)) ind g u unit gl ul (gm ▸ gp) up
    (by simpa only [f,value] using gnon) em hi (lp.trans_le lh)
  obtain ⟨T,Tp,Tb⟩:=bounded W Y U ou reg R ins
  obtain ⟨A₂,C₂,h₂,a₂,c₂,h₂p,V⟩:=KernelUpper.physicalNormUpper r n m hr lo hi R lp lh Rp D
    (fun s hs=>(rd s hs).2) f R T Rp Tp.le (fun i=>aff_chain Y U ou reg R ins (coord W i) 0)
    Tb W s s0 st p (fun j=>(pw j).le) v apx
  obtain ⟨N,np,nb⟩:=mod_bound W Y U M
  let Cl:=(1+2*hi)*(1+C₁)+γ*P
  let Cu:=C₂*(1+N)
  let C:=Cl+Cu
  have hip:=lp.trans_le lh
  have clp : 0<Cl := by dsimp [Cl]; positivity
  have cup : 0<Cu := by dsimp [Cu]; positivity
  have cp : 0<C := add_pos clp cup
  let Ar:=max A₁ A₂
  refine ⟨gp,m,Ar,C,min R (min h₁ h₂),mc,a₁.trans (le_max_left ..),cp,
    lt_min Rp (lt_min h₁p h₂p),?_⟩
  intro x w z H β inj hz hw ws rx rz hH hs βl βh
  have zd:= (rd z (rz.trans (hs.trans (min_le_left ..)))).2
  obtain ⟨μ,site,prob,supp,phy,ij,anch,atR,mass,_,Upp⟩:=V x w z H β inj hz hw ws rx rz hH
    (hs.trans ((min_le_right ..).trans (min_le_right ..))) βl βh
  have hR (j) : |site (Sum.inl j)|≤Ar*H := (atR j).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hH.le)
  refine ⟨μ,site,prob,supp,phy,ij,anch,hR,mass,?_⟩
  intro ω ωp modg
  have mr (k y) (hy : |y|≤A₂*H) : |f k M y-f k M 0|≤N*ω := (nb k y).trans
    (mul_le_mul_of_nonneg_left (modg y (hy.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hH.le))) np.le)
  have vec : (fun y=>W (KernelUpper.curve f y))=Y := funext (value W Y U)
  have uu:=Upp (N*ω) (mul_nonneg np.le ωp) mr
  rw [vec,matchv] at uu
  let δ:=gapScale x w z*β
  let Aset:=values Y D x w z (massScale x w z*profile β)
  have βp:=lp.trans_le βl
  have δp : 0<δ := mul_pos (harmonic_positive hr inj hz hw) βp
  have sumpos:=add_nonneg hH.le ωp
  have nw : ‖lawGap Y x w μ‖≤δ*(γ+C*(H+ω)) := by
    apply uu.trans (mul_le_mul_of_nonneg_left (add_le_add_left _ γ) δp.le)
    dsimp only [C,Cu]
    nlinarith only [mul_nonneg clp.le sumpos,mul_nonneg c₂.le ωp,mul_nonneg (mul_nonneg c₂.le np.le) hH.le]
  have mem : ‖lawGap Y x w μ‖∈Aset := ⟨μ,prob,supp.mono (fun _ ⟨j,eq⟩=>eq ▸ phy j),mass,rfl⟩
  have bd : BddBelow Aset := ⟨0,fun _ ⟨_,_,_,_,eq⟩=>eq ▸ norm_nonneg _⟩
  have low : δ*(γ-C*(H+ω))≤sInf Aset := by
    apply le_csInf ⟨_,mem⟩
    rintro v' ⟨ν,pr,su,ma,rfl⟩
    haveI:=pr
    have it:=ClusterCompactChart.integrableLaws D K dmeas kc F Y cf cy φ im val ν su
    have ll:=L x w z H β inj hz hw ws rx rz zd hH (hs.trans ((min_le_right ..).trans (min_le_left ..)))
      βp βh ν su it ma ω (fun y hy=>modg y (hy.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hH.le)))
    rw [gm] at ll
    let E0:=(1+2*β)*(ω+C₁*H)
    change δ*(γ-E0)≤(1+P*H)*‖lawGap Y x w ν‖ at ll
    have escale : E0+γ*(P*H)≤C*(H+ω) := by
      have uβ:=mul_le_mul_of_nonneg_right βh (show 0≤ω+C₁*H by positivity)
      dsimp only [E0,C,Cl]
      nlinarith only [uβ,mul_nonneg cup.le sumpos,mul_nonneg gp.le (mul_nonneg pn ωp),
        mul_nonneg (show 0≤1+2*hi by positivity) hH.le,
        mul_nonneg (mul_nonneg (show 0≤1+2*hi by positivity) c₁.le) ωp]
    by_cases small : ‖lawGap Y x w ν‖≤δ*γ
    · have ex:=mul_le_mul_of_nonneg_left small (mul_nonneg pn hH.le)
      nlinarith only [ex,ll,mul_le_mul_of_nonneg_left escale δp.le]
    · nlinarith only [le_of_not_ge small,mul_nonneg δp.le (mul_nonneg cp.le sumpos)]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,nw⟩
  · have t:=(le_div_iff₀ δp).mpr (by linarith only [low] : (γ-C*(H+ω))*δ≤sInf Aset)
    linarith only [t]
  · have t:=(div_le_iff₀ δp).mpr (by linarith only [(csInf_le bd mem).trans nw] : sInf Aset≤(γ+C*(H+ω))*δ)
    linarith only [t]
end KernelDistance