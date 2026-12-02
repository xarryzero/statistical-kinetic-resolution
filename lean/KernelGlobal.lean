import KernelBarrier
open Set Finset Polynomial KernelMoving KernelBarrier
open scoped BigOperators
noncomputable section
namespace KernelGlobal

theorem compact_margin {D : Set ℝ} (Dc : IsCompact D) (h : ℝ→ℝ)
    (hc : ContinuousOn h D) (hpos : ∀x∈D,x≠0 → 0<h x) (ρ : ℝ) (rp : 0<ρ) :
    ∃ m : ℝ,0<m ∧ ∀x∈D,ρ≤|x| → m≤h x := by
  let S:=D ∩ {x : ℝ | ρ≤|x|}
  have sc : IsCompact S := Dc.inter_right (isClosed_le continuous_const continuous_abs)
  by_cases ne : S.Nonempty
  · obtain ⟨y,hy,mn⟩:=sc.exists_isMinOn ne (hc.mono inter_subset_left)
    refine ⟨h y,hpos y hy.1 (fun eq=>by have hh:=hy.2; change ρ≤|y| at hh; simp [eq] at hh; linarith),?_⟩
    exact fun x hx hρ=>mn ⟨hx,hρ⟩
  · exact ⟨1,zero_lt_one,fun x hx hρ=>False.elim (ne ⟨x,hx,hρ⟩)⟩

theorem positive_near (g : ℝ→ℝ) (hc : ContinuousAt g 0) (gp : 0<g 0) :
    ∃ρ : ℝ,0<ρ ∧ ∀x,|x|≤ρ → g 0/2≤g x := by
  obtain ⟨d,dp,hh⟩:=Metric.continuousAt_iff.mp hc (g 0/2) (by positivity)
  refine ⟨d/2,by positivity,?_⟩
  intro x hx
  have d1 : dist x 0<d := by rw [Real.dist_eq,sub_zero]; linarith
  have q:=hh d1
  rw [Real.dist_eq,abs_lt] at q
  linarith

/-- An arbitrary physical domain may be noncompact if it satisfies the same
strict escape-margin condition. A compact regular domain supplies it automatically.
The bound uses the modulus of the actual top derivative and imposes no separation
on the r moving double contacts. -/
theorem barrier {r} (hr : 0<r) (f : Fin (2*r+1)→ℕ→ℝ→ℝ) (g u : ℕ→ℝ→ℝ)
    (R B : ℝ) (rp : 0<R) (bp : 0<B) (D : Set ℝ)
    (df : ∀j,chain (2*r) (f j) R) (dg : chain (2*r) g R) (du : chain (2*r) u R)
    (fb : ∀j y,y∈Icc (-R) R → |f j (2*r) y|≤B)
    (gb : ∀y∈Icc (-R) R,|g (2*r) y|≤B) (ub : ∀y∈Icc (-R) R,|u (2*r) y|≤B)
    (raw : ∀j y,y∈D → |f j 0 y|≤B) (hi : IsUnit (jet f).det)
    (gz : ∀m<2*r,g m 0=0) (uz : ∀m<2*r,u m 0=0)
    (gc : ContinuousAt (g (2*r)) 0) (uc : ContinuousAt (u (2*r)) 0)
    (gp : 0<g (2*r) 0) (up : 0<u (2*r) 0) (nn : ∀y∈D,0≤g 0 y)
    (escape : ∀ρ : ℝ, 0<ρ → ∃m : ℝ, 0<m ∧ ∀y∈D,ρ≤|y| → m≤u 0 y) :
    ∃ W K C h : ℝ,0<W ∧ 0<K ∧ 0<C ∧ 0<h ∧ ∀ H : ℝ,0<H → H≤h →
      ∀V : Finset ℝ,V.card=r → (∀y∈V,|y|≤H) → ∃ b d : Fin (2*r+1)→ℝ,‖b‖≤K*H ∧ ‖d‖≤K*H ∧
      (∀y∈D,0≤moved f g b 0 y+W*H*moved f u d 0 y) ∧
      ∀ω : ℝ,(∀y,|y|≤H → |g (2*r) y-g (2*r) 0|≤ω) → ∀x,|x|≤H →
      |(moved f g b 0 x+W*H*moved f u d 0 x)-((Lagrange.nodal V id).eval x)^2*top (2*r) g| ≤
        ((Lagrange.nodal V id).eval x)^2*(ω+C*H) := by
  obtain ⟨A,hg,ap,hgp,mg⟩:=move hr f g R B rp bp df dg fb gb hi gz
  obtain ⟨A',hu,a'p,hup,mu⟩:=move hr f u R B rp bp df du fb ub hi uz
  obtain ⟨s,sp,gs⟩:=positive_near _ gc gp
  obtain ⟨t,tp,us⟩:=positive_near _ uc up
  let ρ:=min R (min s t)
  have ρp : 0<ρ := lt_min rp (lt_min sp tp)
  have ρR : ρ≤R := min_le_left .. 
  obtain ⟨m,mp,mar⟩:=escape ρ ρp
  let K:=A+A'
  have kp : 0<K := add_pos ap a'p
  let G:ℝ:=((2*r+1:ℕ):ℝ)*B
  have gn : 0<G := by dsimp [G]; positivity
  let L:=G*K
  have lp : 0<L := mul_pos gn kp
  let W:=1+2*L/m
  have wp : 0<W := by dsimp [W]; positivity
  have wm : 2*L≤W*m := by dsimp only [W]; field_simp; linarith
  let C:=L+W*(B+1)
  have cp : 0<C := by dsimp [C]; positivity
  let h0:=min (min (g (2*r) 0/2) (u (2*r) 0/2)) (min (m/2) 1)
  have hp0 : 0<h0 := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) zero_lt_one)
  refine ⟨W,K,C,min (min hg hu) (min ρ (h0/L)),wp,kp,cp,
    lt_min (lt_min hgp hup) (lt_min ρp (div_pos hp0 lp)),?_⟩
  intro H hp hs V vc hv
  have hrho:=hs.trans ((min_le_right ..).trans (min_le_left ..))
  change H≤ρ at hrho
  have hl : L*H≤h0 := by
    have e:=(le_div_iff₀ lp).mp (hs.trans ((min_le_right ..).trans (min_le_right ..))); linarith only [e]
  obtain ⟨b,bb,b0,b1,_⟩:=mg H hp (hs.trans ((min_le_left ..).trans (min_le_left ..))) V vc hv
  obtain ⟨d,dd,d0,d1,_⟩:=mu H hp (hs.trans ((min_le_left ..).trans (min_le_right ..))) V vc hv
  have bk : ‖b‖≤K*H := bb.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hp.le)
  have dk : ‖d‖≤K*H := dd.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hp.le)
  have corr (a : Fin (2*r+1)→ℝ) (ak : ‖a‖≤K*H) (j : ℕ) (x : ℝ) (bound : ∀i,|f i j x|≤B) :
      |sumF f a j x|≤L*H :=
    (raw_bound f a j x B bound).trans ((mul_le_mul_of_nonneg_left ak gn.le).trans_eq (by dsimp [L]; ring))
  have far (a : Fin (2*r+1)→ℝ) (ak : ‖a‖≤K*H) (x : ℝ) (hx : x∈D) :=
    corr a ak 0 x (fun i=>raw i x hx)
  have near (a : Fin (2*r+1)→ℝ) (ak : ‖a‖≤K*H) (x : ℝ) (hx : |x|≤ρ) :=
    corr a ak (2*r) x (fun i=>fb i x (abs_le.mp (hx.trans ρR)))
  refine ⟨b,d,bk,dk,?_,?_⟩
  · intro x xd
    by_cases local' : |x|≤ρ
    · have vρ (v) (vv : v∈V) := (hv v vv).trans hrho
      obtain ⟨y,hy,gy⟩:=near_point hr f g b ρ R ρp.le ρR df dg V vc vρ b0 b1 x local'
      obtain ⟨z,hz,uz'⟩:=near_point hr f u d ρ R ρp.le ρR df du V vc vρ d0 d1 x local'
      have gy' : 0≤moved f g b (2*r) y := by
        have hy1:=gs y (hy.trans ((min_le_right ..).trans (min_le_left ..)))
        have gl : h0≤g (2*r) 0/2 := (min_le_left ..).trans (min_le_left ..)
        dsimp only [moved]; linarith only [hy1,gl,hl,(abs_le.mp (near b bk y hy)).1]
      have uz'' : 0≤moved f u d (2*r) z := by
        have hz1:=us z (hz.trans ((min_le_right ..).trans (min_le_right ..)))
        have ul : h0≤u (2*r) 0/2 := (min_le_left ..).trans (min_le_right ..)
        dsimp only [moved]; linarith only [hz1,ul,hl,(abs_le.mp (near d dk z hz)).1]
      rw [gy,uz']; positivity
    · have hx:=le_of_not_ge local'
      have gl : -(L*H)≤moved f g b 0 x := by
        dsimp only [moved]; linarith only [nn x xd,(abs_le.mp (far b bk x xd)).1]
      have uH : h0≤m/2 := (min_le_right ..).trans (min_le_left ..)
      have ul : m/2≤moved f u d 0 x := by
        dsimp only [moved]; linarith only [mar x xd hx,uH,hl,(abs_le.mp (far d dk x xd)).1]
      have cmp : L*H≤W*H*(m/2) := calc
        _ = (2*L)*(H/2) := by ring
        _ ≤ (W*m)*(H/2) := mul_le_mul_of_nonneg_right wm (by positivity)
        _ = _ := by ring
      have fin:=cmp.trans (mul_le_mul_of_nonneg_left ul (mul_nonneg wp.le hp.le))
      linarith only [gl,fin]
  · intro ω modg x hx
    let Q:=((Lagrange.nodal V id).eval x)^2
    have qn : 0≤Q := sq_nonneg _
    have e1:=near_error hr f g b H R B ω hp.le (hrho.trans ρR) df dg
      (fun i y hy=>fb i y (abs_le.mp (hy.trans (hrho.trans ρR)))) modg V vc hv b0 b1 x hx
    obtain ⟨y,hy,ue⟩:=near_point hr f u d H R hp.le (hrho.trans ρR) df du V vc hv d0 d1 x hx
    have yl:=hy.trans hrho
    have ul:=ub y (abs_le.mp (yl.trans ρR))
    have s1:=near d dk y yl
    have h01 : h0≤1 := (min_le_right ..).trans (min_le_right ..)
    have md : |moved f u d (2*r) y|≤B+1 :=
      (abs_add_le ..).trans (add_le_add ul (s1.trans (hl.trans h01)))
    have eu : |moved f u d 0 x|≤Q*(B+1) := by
      rw [ue,abs_mul,abs_of_nonneg qn,abs_div,abs_of_pos (by positivity : 0<((2*r).factorial:ℝ))]
      apply mul_le_mul_of_nonneg_left _ qn
      exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos (2*r))).trans md
    have egb := mul_le_mul_of_nonneg_left bk gn.le
    change G*‖b‖≤G*(K*H) at egb
    change |_ - Q*top (2*r) g| ≤ Q*(ω+G*‖b‖) at e1
    change |_ - Q*top (2*r) g| ≤ Q*(ω+C*H)
    rw [add_sub_right_comm]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (mul_nonneg wp.le hp.le)]
    apply (add_le_add e1 (mul_le_mul_of_nonneg_left eu (mul_nonneg wp.le hp.le))).trans
    dsimp only [C,L]
    nlinarith only [mul_le_mul_of_nonneg_left egb qn]

end KernelGlobal