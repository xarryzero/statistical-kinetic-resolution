import KernelDesign
open Set Finset Filter MeasureTheory KernelDesign KernelMoving KernelMeasurement KernelBarrier
open ClusterCardinal
open scoped Topology BigOperators
noncomputable section
namespace KernelNaturalLower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem compactBound {K : Set ℝ} (kc : IsCompact K) {F : ℝ→E} (ct : ContinuousOn F K) :
    ∃Z : ℝ,0<Z ∧ ∀x∈K,‖F x‖≤Z := by
  by_cases ne : K.Nonempty
  · obtain ⟨y,_,hy⟩:=kc.exists_isMaxOn ne ct.norm
    exact ⟨1+‖F y‖,by positivity,fun x hx=>(hy hx).trans (le_add_of_nonneg_left zero_le_one)⟩
  · exact ⟨1,zero_lt_one,fun y hy=>False.elim (ne ⟨y,hy⟩)⟩

theorem lower {r : ℕ} (hr : 0<r) (Y : ℝ→E) (D U : Set ℝ) (ou : IsOpen U)
    (reg : ContDiffOn ℝ (2*r) Y U) (R : ℝ) (rp : 0<R) (ins : Icc (-R) R⊆U)
    (Z : ℝ) (zp : 0<Z) (yb : ∀s∈D,‖Y s‖≤Z)
    (ind : LinearIndependent ℝ (fun j : Fin (2*r)=>B Y U (j.val+1)))
    (g u : E→L[ℝ]ℝ) (unit : ‖g‖≤1)
    (gl : ∀j,0<j → j<2*r → g (B Y U j)=0) (ul : ∀j,0<j → j<2*r → u (B Y U j)=0)
    (gp : 0<g (B Y U (2*r))) (up : 0<u (B Y U (2*r)))
    (pos : ∀x∈D,0≤g (Y x-Y 0))
    (escape : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀y∈D,ρ≤|y| → m≤u (Y y-Y 0))
    (βmax : ℝ) (bm : 0<βmax) :
    ∃ A' K P h : ℝ,1≤A' ∧ 0<K ∧ 0≤P ∧ 0<h ∧
    ∀ (x w : Fin r→ℝ) (z H β : ℝ),Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) →
    (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → z∈D → 0<H → H≤h → 0<β → β≤βmax →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ,y∈D) → Integrable Y μ →
      massScale x w z*profile β≤μ.real {z} →
      ∀ω : ℝ,(∀y,|y|≤A'*H → ‖A Y U (2*r) y-A Y U (2*r) 0‖≤ω) →
      gapScale x w z*β*(g (B Y U (2*r))-(1+2*β)*(ω+K*H))≤(1+P*H)*‖lawGap Y x w μ‖ := by
  classical
  let M:=2*r
  have mp : 0<M := by dsimp [M]; omega
  let F:=A Y U M
  obtain ⟨T,tp,tb⟩:=compactBound (F:=F) isCompact_Icc
    ((reg.continuousOn_iteratedDerivWithin (m:=M) (by rfl) ou.uniqueDiffOn).mono ins)
  obtain ⟨l,c,dic⟩:=dictionary Y U ind
  let q:=fun L : E→L[ℝ]ℝ=>affine Y U L (-L (Y 0))
  have qv (L : E→L[ℝ]ℝ) (y) : q L 0 y=L (Y y-Y 0) := by
    rw [map_sub,show q L 0 y= -L (Y 0)+L (Y y) from aff_value ..]; ring
  let S:=1+‖g‖+‖u‖+∑j,‖l j‖
  let C:=1+∑j,|c j|
  have ln := sum_nonneg (s:=univ) (fun j _=>norm_nonneg (l j))
  have cn := sum_nonneg (s:=univ) (fun j _=>abs_nonneg (c j))
  have sp : 0<S := by dsimp [S]; linarith only [ln,norm_nonneg g,norm_nonneg u]
  have cp : 0<C := by dsimp [C]; linarith only [cn]
  have ls (j) : ‖l j‖≤S := by
    have h:=single_le_sum (s:=univ) (fun j _=>norm_nonneg (l j)) (mem_univ j)
    dsimp [S]; linarith only [h,norm_nonneg g,norm_nonneg u]
  have gs : ‖g‖≤S := by dsimp [S]; linarith only [ln,norm_nonneg u]
  have us : ‖u‖≤S := by dsimp [S]; linarith only [ln,norm_nonneg g]
  let big:=C+S*(Z+T)
  have bigp : 0<big := by dsimp [big]; positivity
  have topb (L : E→L[ℝ]ℝ) (a : ℝ) (bound : ‖L‖≤S) (y) (hy:y∈Icc (-R) R) :
      |affine Y U L a M y|≤big := by
    have le: |L (F y)|≤S*T := (L.le_opNorm _).trans (mul_le_mul bound (tb _ hy) (norm_nonneg _) sp.le)
    simp only [affine,mp.ne',if_false,zero_add]
    apply le.trans
    dsimp only [big]; nlinarith only [cp,mul_pos sp zp]
  have raw (j y) (hy : y∈D) : |affine Y U (l j) (c j) 0 y|≤big := by
    rw [aff_value]
    have cs: |c j|≤C := (single_le_sum (s:=univ) (fun i _=>abs_nonneg (c i)) (mem_univ j)).trans (by dsimp [C]; linarith)
    apply (abs_add_le ..).trans ((add_le_add cs ((l j).le_opNorm _)).trans _)
    have e:=mul_le_mul (ls j) (yb y hy) (norm_nonneg _) sp.le
    dsimp only [big]; nlinarith only [e,mul_pos sp tp]
  have z0 : (0:ℝ)∈U := ins (abs_le.mp (by simpa using rp.le : |(0:ℝ)|≤R))
  have van (L : E→L[ℝ]ℝ) (low : ∀j,0<j→j<M→L (B Y U j)=0) (j : ℕ) (hj:j<M) : q L j 0=0 := by
    by_cases zero:j=0
    · subst j; simp [qv]
    · have h:=aff_top Y U L (-L (Y 0)) (Nat.pos_of_ne_zero zero)
      rw [low _ (Nat.pos_of_ne_zero zero) hj] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have pt (L : E→L[ℝ]ℝ) (p : 0<L (B Y U M)) : 0<q L M 0 := by
    have e:=aff_top Y U L (-L (Y 0)) mp
    exact (div_pos_iff_of_pos_right (by positivity : 0<(M.factorial:ℝ))).mp (e.symm ▸ p)
  obtain ⟨A',K,P,h,a1,kp,pn,hp,lo⟩:=KernelPhysical.norm_lower hr Y D
    (fun j=>affine Y U (l j) (c j)) (q g) (q u) c _ _ l g u
    (fun j y=>aff_value ..) (fun y=>aff_value ..) (fun y=>aff_value ..) unit R big βmax rp bigp bm
    (fun j=>aff_chain Y U ou reg R ins (l j) (c j)) (aff_chain Y U ou reg R ins g _) (aff_chain Y U ou reg R ins u _)
    (fun j=>topb _ _ (ls j)) (topb _ _ gs) (topb _ _ us) raw (by rw [dic,Matrix.det_one]; exact isUnit_one)
    (van g gl) (van u ul) ((aff_cont Y U ou reg g _ 0 z0).continuousAt (ou.mem_nhds z0))
    ((aff_cont Y U ou reg u _ 0 z0).continuousAt (ou.mem_nhds z0)) (pt g gp) (pt u up)
    (by simpa only [qv] using pos) (by simpa only [qv] using escape)
  refine ⟨A',K,P,h,a1,kp,pn,hp,?_⟩
  intro x w z H β ix neq wt ws rx rz zd hH hs βp βh μ prob su it ha ω mo
  have p:=lo x w z H β ix neq wt ws rx rz zd hH hs βp βh μ su it ha ω
    (fun y hy=>(aff_mod Y U g _ M y).trans ((mul_le_mul_of_nonneg_right unit (norm_nonneg _)).trans
      (by simpa using mo y hy)))
  simpa only [top,q,aff_top Y U g (-g (Y 0)) (show 0<2*r from mp)] using p
end KernelNaturalLower