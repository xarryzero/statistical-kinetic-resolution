import SharpTwo
namespace SharpTwo
open Filter Set MeasureTheory Topology
noncomputable section

/-- A genuine sequential collision limit for all fixed positive definite
two-channel covariances; the infimum includes every physically supported law. -/
theorem two_channel_collision {A B C x a : ℝ}
    (hA : 0<A) (hD : 0<det A B C) (hx : x ∈ Ioo (0:ℝ) 1)
    (ha : 0≤a) (ha' : a<1) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ n, h n ≠ 0) :
    Tendsto (fun n => sInf (risks A B C x (h n) a)/(h n)^4)
      atTop (𝓝 ((odds a)^2 / var A B C (2*x))) := by
  let P := fun n => slope x (h n) a
  let V := fun n => var A B C (P n)
  let V0 := var A B C (2*x)
  let T := odds a
  let K := fun n => T*(B-A*P n)/(V n)
  let K0 := T*(B-A*(2*x))/V0
  let E := fun n => (1+T)*(K n)^2
  let E0 := (1+T)*K0^2
  let Y := fun n => x + ((h n)^2*(K n)-a*(h n))/(1-a)
  have hp : Tendsto P atTop (𝓝 (2*x)) := by
    simpa [P,slope] using (tendsto_const_nhds (x:=2)).mul
      ((tendsto_const_nhds (x:=x)).sub ((tendsto_const_nhds (x:=odds a)).mul hh))
  have hv : Tendsto V atTop (𝓝 V0) := by
    dsimp [V,V0,var]
    exact ((tendsto_const_nhds (x:=C)).sub ((tendsto_const_nhds (x:=2*B)).mul hp)).add
      ((tendsto_const_nhds (x:=A)).mul (hp.pow 2))
  have hV0 : V0 ≠ 0 := (var_pos hA hD _).ne'
  have hk : Tendsto K atTop (𝓝 K0) :=
    ((tendsto_const_nhds (x:=T)).mul ((tendsto_const_nhds (x:=B)).sub
       ((tendsto_const_nhds (x:=A)).mul hp))).div hv hV0
  have he : Tendsto E atTop (𝓝 E0) := tendsto_const_nhds.mul (hk.pow 2)
  have hzlim : Tendsto (fun n => x+h n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add hh
  have hylim : Tendsto Y atTop (𝓝 x) := by
    simpa [Y] using (tendsto_const_nhds (x:=x)).add
      ((((hh.pow 2).mul hk).sub ((tendsto_const_nhds (x:=a)).mul hh)).div_const (1-a))
  have hpair : ∀ᶠ n in atTop, x+h n ∈ Ioc (0:ℝ) 1 ∧ Y n ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [hzlim.eventually_const_lt hx.1, hzlim.eventually_lt_const hx.2,
      hylim.eventually_const_lt hx.1,hylim.eventually_lt_const hx.2] with n l u l' u'
    exact ⟨⟨l,u.le⟩,l',u'.le⟩
  let L := fun n => T^2 / V n
  let U := fun n => L n + 2*T*(h n)^2*E n / V n + A*(h n)^4*(E n)^2/det A B C
  have hL : Tendsto L atTop (𝓝 (T^2 / V0)) :=
    tendsto_const_nhds.div hv hV0
  have hU : Tendsto U atTop (𝓝 (T^2 / V0)) := by
    simpa [U] using (hL.add ((((tendsto_const_nhds (x:=2*T)).mul
      (hh.pow 2)).mul he).div hv hV0)).add
      ((((tendsto_const_nhds (x:=A)).mul (hh.pow 4)).mul (he.pow 2)).div_const (det A B C))
  have hbound : ∀ᶠ n in atTop, L n ≤ sInf (risks A B C x (h n) a)/(h n)^4 ∧
      sInf (risks A B C x (h n) a)/(h n)^4 ≤ U n := by
    filter_upwards [hpair] with n hz
    have hu : shift A B C (P n) (intercept (h n) a) = (h n)^2*K n := by
      simp only [shift,intercept,K,V,T]; ring
    have hy : x+(shift A B C (P n) (intercept (h n) a)-a*(h n))/(1-a) ∈ Ioc (0:ℝ) 1 := by
      rw [hu]; exact hz.2
    have hbr := sharp_bracket hA hD ha ha' hz.1 hy
    dsimp only at hbr
    have ll : (intercept (h n) a)^2/(var A B C (P n)) = L n * (h n)^4 := by
      dsimp [intercept,L,V,T]; ring
    have ee : (1+odds a)*(shift A B C (P n) (intercept (h n) a))^2=(h n)^4*(E n) := by
      rw [hu]; dsimp [E,T]; ring
    have qpos : 0 < (h n)^4 := by
      rw [show (4:ℕ)=2*2 by decide, pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero 2 (hn n))
    constructor
    · apply (le_div_iff₀ qpos).mpr
      rw [← ll]; exact hbr.2.1
    · apply (div_le_iff₀ qpos).mpr
      apply hbr.2.2.trans_eq
      change _ = U n * (h n)^4
      dsimp only [P] at ee ll
      rw [ee,ll]
      dsimp only [U,intercept,V,T,P,L]
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (hbound.mono (fun _ v => v.1)) (hbound.mono (fun _ v => v.2))

end
end SharpTwo
#print axioms SharpTwo.two_channel_collision

