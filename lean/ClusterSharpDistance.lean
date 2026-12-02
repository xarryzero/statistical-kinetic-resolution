import ClusterObservedNorm

/-! Uniform asymptotics for the actual infimum over physical laws when provided
with static primal/dual design witnesses. All such design data precede the
moving reference, query, odds and the quantified probability measures. -/
open Finset Set MeasureTheory ClusterJets ClusterCardinal ClusterBarrier
open ClusterObservedNorm ClusterRemoteUpper ClusterReadings
open scoped BigOperators
noncomputable section
namespace ClusterSharpDistance

def values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n r : ℕ}
    (a : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (l : ℝ)
    (x w : Fin r→ℝ) (z mass : ℝ) : Set ℝ :=
  {t | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, l≤s) ∧
    mass≤μ.real {z} ∧ t=‖W (reading a x w μ)‖}

theorem physicalNormUpper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r n m : ℕ) (hr : 0<r) (lo hi l : ℝ) (hlo : 0<lo) (hhi : lo≤hi) (lp : l<0)
    (a : Fin n→ℝ) (W : (Fin n→ℝ) ≃L[ℝ] E) (u : Fin (2*r+1)→ℝ)
    (u0 : u 0=0) (ut : u (Fin.last (2*r))=1) (c : Fin m→ℝ) (cn : ∀j,0≤c j)
    (v : Fin m→Fin n→ℝ) (remote : ∀H : ℝ, 0<H → ∃y : Fin m→ℝ, (∀j,l≤y j) ∧
      ∀j k,|Real.exp (a k*y j)-v j k|≤H) :
    ∃ R K h : ℝ,1≤R ∧ 0<K ∧ 0<h ∧ ∀ (x w : Fin r→ℝ) (z H β : ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    |z|≤H → 0<H → H≤h → lo≤β → β≤hi →
    ∃ (μ : Measure ℝ) (sites : Fin (r+1)⊕Fin m→ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ y ∂μ,y∈Set.range sites) ∧ (∀j,l≤sites j) ∧
      Function.Injective (fun j=>sites (Sum.inl j)) ∧ (∃j,sites (Sum.inl j)=z) ∧
      (∀j,|sites (Sum.inl j)|≤R*H) ∧ massScale x w z*profile β≤μ.real {z} ∧
      ‖W (reading a x w μ)‖≤(gapScale x w z*β)*(‖W (target a (fun _=>1) u c v)‖+K*H) := by
  classical
  obtain ⟨R,M,h,R1,mp,hp,upper⟩ := fullFiniteRecovery r n m hr lo hi l hlo hhi lp a (fun _=>1) u u0 ut c cn v
    (by simpa only [one_mul] using remote)
  let L := ‖(W : (Fin n→ℝ) →L[ℝ] E)‖
  let K := 1+L*M/lo
  have ln : 0≤L := norm_nonneg _
  have kp : 0<K := by dsimp [K]; positivity
  have base : L*M≤lo*K := by dsimp only [K]; field_simp; linarith only [hlo]
  refine ⟨R,K,h,R1,kp,hp,?_⟩
  intro x w z H β hx hz hw ws rx rz Hp hs lb ub
  obtain ⟨μ,sites,prob,supp,sy,yinj,anch,yr,mass,obs⟩ := upper x w z H β hx hz hw ws rx rz Hp hs lb ub
  let t := target a (fun _=>1) u c v
  let X := reading a x w μ
  let D := gapScale x w z
  let δ := D*β
  have bp := hlo.trans_le lb
  have dp : 0<D := harmonic_positive hr hx hz hw
  have δp : 0<δ := mul_pos dp bp
  have er : ‖X-δ • t‖ ≤ M*(D*H) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    simpa only [X,δ,D,reading,t,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,one_mul] using obs k
  have eW := W.toContinuousLinearMap.le_opNorm (X-δ • t)
  change _≤L*_ at eW
  have cap : L*M ≤ β*K := base.trans (mul_le_mul_of_nonneg_right lb kp.le)
  have nw : ‖W (δ • t)‖=δ*‖W t‖ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos δp]
  refine ⟨μ,sites,prob,supp,sy,yinj,anch,yr,mass,?_⟩
  change ‖W X‖≤δ*(‖W t‖+K*H)
  calc
    _ ≤ ‖W (X-δ • t)‖+‖W (δ • t)‖ := by simpa only [map_sub,sub_add_cancel] using norm_add_le (W X-W (δ • t)) (W (δ • t))
    _ ≤ L*(M*(D*H))+δ*‖W t‖ := by rw [nw]; exact add_le_add_right (eW.trans (mul_le_mul_of_nonneg_left er ln)) _
    _ ≤ _ := by dsimp only [δ]; nlinarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg dp.le Hp.le)]

/-- The only nonprimitive hypotheses are on the fixed design: a remote plan
matching the norm-one support vector and a positive escape witness. No asymptotic,
moving certificate or measure-recovery statement is assumed. -/
theorem matchedDistance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r n m : ℕ} (hr : 0<r) (a : Fin n→ℝ) (an : ∀i,a i≤0)
    (W : (Fin n→ℝ) ≃L[ℝ] E) (u : Fin (2*r+1)→ℝ)
    (u0 : u 0=0) (ut : u (Fin.last (2*r))=1) (p : Fin m→ℝ) (pn : ∀j,0≤p j)
    (v : Fin m→Fin n→ℝ) (l lo hi : ℝ) (lp : l<0) (hlo : 0<lo) (hhi : lo≤hi)
    (remote : ∀H : ℝ, 0<H → ∃y : Fin m→ℝ, (∀j,l≤y j) ∧ ∀j k,|Real.exp (a k*y j)-v j k|≤H)
    (c e : Fin (n+1)→ℝ) (ind : Fin (2*r+1)→Fin (n+1))
    (si : Function.Injective (fun j=>extend a (ind j))) (unit : ∀y : Fin n→ℝ,pairing c (extend y)≤‖W y‖)
    (cj : ∀j<2*r, expJet (extend a) c j 0=0) (ej : ∀j<2*r, expJet (extend a) e j 0=0)
    (tc : 0<top (r:=r) (extend a) c) (te : 0<top (r:=r) (extend a) e)
    (global : ∀x,l≤x → 0≤expJet (extend a) c 0 x)
    (margin : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀x,l≤x → ρ≤|x|→m≤expJet (extend a) e 0 x)
    (matchValue : ‖W (target a (fun _=>1) u p v)‖=top (r:=r) (extend a) c) :
    ∃ K h : ℝ,0<K ∧ 0<h ∧ ∀ (x w : Fin r→ℝ)(z H β : ℝ),
    Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) →
    |z|≤H → l≤z → 0<H → H≤h → lo≤β → β≤hi →
    |sInf (values a W l x w z (massScale x w z*profile β))/(gapScale x w z*β)-
      top (r:=r) (extend a) c| ≤ K*H := by
  obtain ⟨A,h,Apos,hpos,L⟩ := physicalNormLower hr a an c e ind si W unit l hi (hlo.trans_le hhi)
    cj ej tc te global margin
  obtain ⟨_,B,h',_,Bpos,h'pos,U⟩ := physicalNormUpper r n m hr lo hi l hlo hhi lp a W u u0 ut p pn v remote
  refine ⟨max A B,min h h',Apos.trans_le (le_max_left ..),lt_min hpos h'pos,?_⟩
  intro x w z H β hx hz hw ws rx rz lz Hp hs lb ub
  obtain ⟨μ,sites,prob,supp,sy,_,_,_,mass,upper⟩ := U x w z H β hx hz hw ws rx rz Hp (hs.trans (min_le_right ..)) lb ub
  rw [matchValue] at upper
  let S := values a W l x w z (massScale x w z*profile β)
  have mem : ‖W (reading a x w μ)‖∈S := ⟨μ,prob,supp.mono (fun _ ⟨j,eq⟩=>eq ▸ sy j),mass,rfl⟩
  have bd : BddBelow S := ⟨0,fun _ ⟨_,_,_,_,eq⟩=>eq ▸ norm_nonneg _⟩
  have bp := hlo.trans_le lb
  have dp := mul_pos (harmonic_positive hr hx hz hw) bp
  have low : gapScale x w z*β*(top (r:=r) (extend a) c-A*H) ≤ sInf S := by
    apply le_csInf ⟨_,mem⟩
    rintro _ ⟨ν,prob',sup',mass',rfl⟩
    letI := prob'
    exact L x w z H β hx hz hw ws rx rz lz Hp (hs.trans (min_le_left ..)) bp ub ν sup' mass'
  have high := (csInf_le bd mem).trans upper
  have lo' : top (r:=r) (extend a) c-A*H≤sInf S/(gapScale x w z*β) := (le_div_iff₀ dp).mpr (by rwa [mul_comm])
  have up' : sInf S/(gapScale x w z*β)≤top (r:=r) (extend a) c+B*H := (div_le_iff₀ dp).mpr (by rwa [mul_comm (top (r:=r) (extend a) c+B*H)])
  change |sInf S/(gapScale x w z*β)-top (r:=r) (extend a) c|≤max A B*H
  apply abs_le.mpr
  exact ⟨by linarith only [lo',mul_le_mul_of_nonneg_right (le_max_left A B) Hp.le],
    by linarith only [up',mul_le_mul_of_nonneg_right (le_max_right A B) Hp.le]⟩

end ClusterSharpDistance