import KernelMeasurement
open Set Finset Polynomial MeasureTheory KernelMoving KernelBarrier KernelMeasurement
open ClusterCardinal ClusterCertificate
open scoped BigOperators
noncomputable section
namespace KernelPhysical

/-- Lower collision bound on the actual norm of the vector of observation errors,
over arbitrary physical probability laws. All norm information is kept through
the unit dual functional for the original observation norm. -/
theorem norm_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r} (hr : 0<r) (Y : ℝ→E) (D : Set ℝ)
    (f : Fin (2*r+1)→ℕ→ℝ→ℝ) (g u : ℕ→ℝ→ℝ)
    (af : Fin (2*r+1)→ℝ) (ag au : ℝ) (lf : Fin (2*r+1)→(E→L[ℝ]ℝ)) (lg lu : E→L[ℝ]ℝ)
    (ef : ∀j y,f j 0 y=af j+lf j (Y y)) (eg : ∀y,g 0 y=ag+lg (Y y))
    (eu : ∀y,u 0 y=au+lu (Y y)) (unit : ‖lg‖≤1)
    (R B βmax : ℝ) (rp : 0<R) (bp : 0<B) (bMp : 0<βmax)
    (df : ∀j,chain (2*r) (f j) R) (dg : chain (2*r) g R) (du : chain (2*r) u R)
    (fb : ∀j y,y∈Icc (-R) R → |f j (2*r) y|≤B)
    (gb : ∀y∈Icc (-R) R,|g (2*r) y|≤B) (ub : ∀y∈Icc (-R) R,|u (2*r) y|≤B)
    (raw : ∀j y,y∈D → |f j 0 y|≤B) (hi : IsUnit (jet f).det)
    (gz : ∀m<2*r,g m 0=0) (uz : ∀m<2*r,u m 0=0)
    (gc : ContinuousAt (g (2*r)) 0) (uc : ContinuousAt (u (2*r)) 0)
    (gp : 0<g (2*r) 0) (up : 0<u (2*r) 0) (nn : ∀y∈D,0≤g 0 y)
    (escape : ∀ρ : ℝ, 0<ρ → ∃m : ℝ, 0<m ∧ ∀y∈D,ρ≤|y| → m≤u 0 y) :
    ∃ A K P h : ℝ,1≤A ∧ 0<K ∧ 0≤P ∧ 0<h ∧
    ∀ (x w : Fin r→ℝ) (z H β : ℝ),Function.Injective x → (∀i,z≠x i) → (∀i,0<w i) →
    (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H → z∈D → 0<H → H≤h → 0<β → β≤βmax →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ,y∈D) → Integrable Y μ →
      massScale x w z*profile β≤μ.real {z} →
      ∀ω : ℝ,(∀y,|y|≤A*H → |g (2*r) y-g (2*r) 0|≤ω) →
      gapScale x w z*β*(top (2*r) g-(1+2*β)*(ω+K*H))≤(1+P*H)*‖lawGap Y x w μ‖ := by
  classical
  obtain ⟨W,T,C,h,wp,tp,cp,hp,bar⟩:=KernelGlobal.barrier hr f g u R B rp bp D df dg du fb gb ub raw hi
    gz uz gc uc gp up nn escape
  let A:=1+(r:ℝ)*(2*βmax)
  have a1 : 1≤A := le_add_of_nonneg_right (by positivity)
  have ap:=zero_lt_one.trans_le a1
  let S:=∑j,‖lf j‖
  have sn : 0≤S := sum_nonneg (fun _ _=>norm_nonneg _)
  let P:=(T*S+W*(‖lu‖+T*S))*A
  have pp : 0≤P := by dsimp only [P]; positivity
  refine ⟨A,C*A,P,(min h 1)/A,a1,mul_pos cp ap,pp,div_pos (lt_min hp zero_lt_one) ap,?_⟩
  intro x w z H β hx hz hw ws rx rz zd hH hs bp' bM μ hm supp it ha ω modg
  have ah : A*H≤min h 1 := by
    have t:=(le_div_iff₀ ap).mp hs; linarith only [t]
  have ahp:=mul_pos ap hH
  have ha1 : H≤A*H := by nlinarith only [mul_le_mul_of_nonneg_right a1 hH.le]
  obtain ⟨V,vc,QV,_,vr,_⟩:=ClusterExactNodes.exactNodes hr x w z β H bp' hx hz hw ws rx rz
  have vr' (y) (hy : y∈V) : |y|≤A*H := by
    apply (vr y hy).trans
    apply mul_le_mul_of_nonneg_right _ hH.le
    dsimp only [A]; nlinarith only [mul_le_mul_of_nonneg_left bM (Nat.cast_nonneg (α:=ℝ) r)]
  obtain ⟨b,d,bb,dd,pos,cl⟩:=bar (A*H) ahp (ah.trans (min_le_left ..)) V vc vr'
  let t:=W*(A*H)
  let ψ (y : ℝ):=moved f g b 0 y+t*moved f u d 0 y
  let L:=(lg+linearSum b lf)+t • (lu+linearSum d lf)
  let c0:=(ag+∑j,b j*af j)+t*(au+∑j,d j*af j)
  have form : ψ=fun y=>c0+L (Y y) := by
    funext y
    dsimp only [ψ,c0,L]
    rw [affine_rep Y f g af ag lf lg ef eg b y,affine_rep Y f u af au lf lu ef eu d y]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
  have it' : Integrable ψ μ := by rw [form]; exact (integrable_const _).add (L.integrable_comp it)
  have cl' (y : ℝ) (yh : |y|≤H) :
      |ψ y-((kernel x w z β).eval y)^2*top (2*r) g|≤((kernel x w z β).eval y)^2*(ω+C*(A*H)) := by
    rw [QV]; exact cl ω modg y (yh.trans ha1)
  have low:=ClusterIntegratedLower.integrateSharp hr x w z β (top (2*r) g) (ω+C*(A*H))
    bp'.le hx hz hw μ ψ it' ha (pos z zd) (supp.mono (fun y hy=>pos y hy)) (cl' z rz) (fun i=>cl' (x i) (rx i))
  have eqn : (∫y,ψ y ∂μ)-∑i,w i*ψ (x i)=L (lawGap Y x w μ) := by
    rw [form]; exact affineGap Y x w μ it ws L c0
  rw [eqn] at low
  have ln:=certificate_norm lf lg lu unit W T (A*H) wp tp ahp (ah.trans (min_le_right ..)) b d bb dd
  have ln' : ‖L‖≤1+P*H := by dsimp only [P,S,L,t]; simpa only [mul_assoc] using ln
  have fin:= (le_abs_self (L (lawGap Y x w μ))).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right ln' (norm_nonneg _)))
  simpa only [mul_assoc] using low.trans fin
end KernelPhysical