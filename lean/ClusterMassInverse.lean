import ClusterPhysicalSites

/-! Invert the verified all-probability-law collision distance. The envelope
below is the supremum of actual atom masses, with the original measurement
norm, finite nonnegative physical rates and a closed data ball. -/
open Set Finset Metric MeasureTheory ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterMassInverse

def envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ→E) (B : E) (q η : ℝ) :=
  sSup {m : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ,0≤k) ∧
    dist B (∫k,f k ∂μ)≤η ∧ m=μ.real {q}}

theorem oddsProfile {v : ℝ} (vp : 0<v) : profile v/(1-profile v)=v := by
  unfold profile
  have vp' : 1+v≠0 := by positivity
  have eq : 1-v/(1+v)=(1+v)⁻¹ := by field_simp [vp']
  rw [eq,div_inv_eq_mul,div_mul_cancel₀ _ vp']

theorem profileMono {a b : ℝ} (an : 0≤a) (ab : a≤b) : profile a≤profile b := by
  unfold profile
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem profileLip {a b : ℝ} (an : 0≤a) (ab : a≤b) : profile b-profile a≤b-a := by
  have bp := an.trans ab
  have diff : profile b - profile a=(b-a)/((1+a)*(1+b)) := by unfold profile; field_simp; ring
  rw [diff]
  exact div_le_self (sub_nonneg.mpr ab) (by nlinarith [mul_nonneg an bp])

theorem bracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (B : E) (q η m₁ m₂ : ℝ)
    (yes : ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ,0≤k) ∧ m₁≤μ.real {q} ∧ dist B (∫k,f k ∂μ)≤η)
    (no : η < infDist B (PhysicalCollision.alternatives (Ici 0) f q m₂)) :
    m₁≤envelope f B q η ∧ envelope f B q η≤m₂ := by
  let S := {m : ℝ | ∃μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ,0≤k) ∧
    dist B (∫k,f k ∂μ)≤η ∧ m=μ.real {q}}
  have bounded : BddAbove S := by
    refine ⟨1,?_⟩;rintro _ ⟨μ,p,_,_,rfl⟩; letI:=p;exact measureReal_le_one
  obtain ⟨μ,p,sp,mass,ds⟩ := yes
  have sy : μ.real {q}∈S := ⟨μ,p,sp,ds,rfl⟩
  refine ⟨mass.trans (le_csSup bounded sy),csSup_le ⟨_,sy⟩ ?_⟩
  rintro _ ⟨ν,prob,sup,dist',rfl⟩
  apply le_of_not_gt
  intro large
  have alt : (∫k,f k ∂ν)∈PhysicalCollision.alternatives (Ici 0) f q m₂ :=
    ⟨ν,prob,sup,large.le,rfl⟩
  exact (not_lt_of_ge ((infDist_le_dist_of_mem alt).trans dist')) no

theorem physicalEnvelope {r n : ℕ} (hr : 0<r) (hn : 2*r≤n) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀i,0<t i) (c : ℝ) (cp : 0<c) (W : (Fin n→ℝ)≃L[ℝ]EuclideanSpace ℝ (Fin n))
    (lo hi : ℝ) (lop : 0<lo) (lh : lo≤hi) :
    let f := PhysicalCollision.expDesign t W.toContinuousLinearMap
    let g := PhysicalCollision.gamma (2*r) (PhysicalCollision.expJet t W.toContinuousLinearMap c) (Ici 0) f c
    ∃ C h : ℝ,0<C ∧ 0<h ∧ ∀(x w : Fin r→ℝ)(z H ξ : ℝ), Function.Injective x →
      (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → 0<H → H≤h →
      lo≤ξ → ξ≤hi →
      |envelope f (∑i,w i • f (c+x i)) (c+z) (g*gapScale x w z*ξ)/massScale x w z-profile ξ|≤C*H := by
  let f := PhysicalCollision.expDesign t W.toContinuousLinearMap
  let g := PhysicalCollision.gamma (2*r) (PhysicalCollision.expJet t W.toContinuousLinearMap c) (Ici 0) f c
  change ∃ C h : ℝ,0<C ∧ 0<h ∧ _
  obtain ⟨gpos,distance⟩ := ClusterTheoremOne.exponentialDistance r n hr hn t ti tp c cp W
  change 0<g at gpos
  let a := profile (lo/2)
  let b := profile (2*hi)
  have hip := lop.trans_le lh
  have ap : 0<a := by dsimp [a,profile];positivity
  have ab : a≤b := profileMono (by positivity) (by linarith)
  have b1 : b<1 := by dsimp [b,profile];apply (div_lt_one (by positivity)).mpr;linarith
  obtain ⟨K₁,h₁,kp₁,hp₁,low⟩ := distance a b ap ab b1
  obtain ⟨m,_,R,K₂,h₂,_,kp₂,hp₂,upper⟩ := ClusterPhysicalSites.finiteWitness hr hn t ti tp c cp W a b ap ab b1
  let K := max K₁ K₂
  let C := (1+2*hi*K)/g
  have kp : 0<K := kp₁.trans_le (le_max_left ..)
  have Cpos : 0<C := by dsimp [C]; positivity
  have Cg : C*g=1+2*hi*K := div_mul_cancel₀ _ gpos.ne'
  refine ⟨C,min (min h₁ h₂) (lo/(2*C)),Cpos,lt_min (lt_min hp₁ hp₂) (by positivity),?_⟩
  intro x w z H ξ hx hz hw ws rx rz HP hs lx xh
  let L := ξ-C*H
  let U := ξ+C*H
  have err : C*H≤lo/2 := by
    have q := (le_div_iff₀ (show 0<2*C by positivity)).mp (hs.trans (min_le_right ..));linarith
  have LP : lo/2≤L := by dsimp [L];linarith
  have UP : U≤2*hi := by dsimp [U];linarith
  have ep : 0≤C*H := by positivity
  have Lx : L≤ξ := by dsimp [L];linarith
  have xU : ξ≤U := by dsimp [U];linarith
  have beta (v : ℝ) (vL : lo/2≤v) (vU : v≤2*hi) : a≤profile v ∧ profile v≤b :=
    ⟨profileMono (by positivity) vL,profileMono ((by positivity:0≤lo/2).trans vL) vU⟩
  have Lp : 0<L := (by positivity:0<lo/2).trans_le LP
  have Up : 0<U := (lop.trans_le lx).trans_le xU
  have boundsL := beta L LP ((Lx.trans xU).trans UP)
  have boundsU := beta U (LP.trans (Lx.trans xU)) UP
  let D := gapScale x w z
  let mass := massScale x w z
  have Dp : 0<D := harmonic_positive hr hx hz hw
  have mp : 0<mass := by
    by_contra! bad
    have drop : D≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) bad
    linarith
  let B := ∑i,w i • f (c+x i)
  obtain ⟨μ,sites,pr,supp,phy,_,_,_,ma,du⟩ := upper x w z H (profile L) hx hz hw ws rx rz HP
    (hs.trans ((min_le_left ..).trans (min_le_right ..))) boundsL.1 boundsL.2
  rw [oddsProfile Lp] at du
  change dist B (∫k,f k ∂μ)≤L*D*(g+K₂*H) at du
  have ll : L*K₂≤2*hi*K := mul_le_mul ((Lx.trans xU).trans UP) (le_max_right ..) kp₂.le (by positivity)
  have uu : U*K₁≤2*hi*K := mul_le_mul UP (le_max_left ..) kp₁.le (by positivity)
  have lowYes : L*(g+K₂*H)≤g*ξ := by
    have q := mul_le_mul_of_nonneg_right ll HP.le
    have cg := congrArg (fun v:ℝ=>v*H) Cg
    dsimp [L] at *; linarith only [q,cg,HP]
  have highNo : g*ξ<U*(g-K₁*H) := by
    have q := mul_le_mul_of_nonneg_right uu HP.le
    have cg := congrArg (fun v:ℝ=>v*H) Cg
    dsimp [U] at *; linarith only [q,cg,HP]
  have dl := low H HP (hs.trans ((min_le_left ..).trans (min_le_left ..))) x w z (profile U)
    hx hz hw ws rx rz boundsU.1 boundsU.2
  rw [oddsProfile Up,add_zero] at dl
  have dl' := (abs_le.mp dl).1
  let Z := PhysicalCollision.finiteGap (Ici 0) f c x w z (profile U)
  change -(U*D*K₁*H)≤Z-U*D*g at dl'
  have dg : g*D*ξ<Z := by nlinarith only [mul_lt_mul_of_pos_right highNo Dp,dl']
  have br := bracket f B (c+z) (g*D*ξ) (mass*profile L) (mass*profile U)
    ⟨μ,pr,supp.mono (fun _ ⟨j,jy⟩=>jy ▸ phy j),ma,du.trans (by nlinarith only [mul_le_mul_of_nonneg_right lowYes Dp.le])⟩
    (by simpa only [Z,PhysicalCollision.finiteGap,mul_comm mass] using dg)
  apply abs_le.mpr
  have BL := (le_div_iff₀ mp).mpr (by simpa only [mul_comm mass] using br.1)
  have BU := (div_le_iff₀ mp).mpr (by simpa only [mul_comm mass] using br.2)
  have q := profileLip Lp.le Lx
  have q' := profileLip (lop.trans_le lx).le xU
  constructor <;> dsimp only [L,U] at q q' <;> linarith only [BL,BU,q,q']

end ClusterMassInverse