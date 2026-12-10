import ClusterRemoteTools
import ClusterAtomic
import KernelTransfer
import Mathlib.Topology.Order.IntermediateValue
open Finset Polynomial Set ClusterGram ClusterAtomic ClusterCardinal
noncomputable section
namespace Round7SharpAnchor

def replaceTop {r : ℕ} (u : Fin (2*r+1) → ℝ) (s : ℝ) (j : Fin (2*r+1)) :=
  if j = Fin.last (2*r) then s else u j

theorem functional_top {r : ℕ} (x w : Fin r → ℝ) (u : Fin (2*r+1) → ℝ)
    (s t η : ℝ) (p : ℝ[X]) :
    functional x w (replaceTop u s) η p = functional x w (replaceTop u t) η p +
      η*(s-t)*p.coeff (2*r) := by
  have e : perturb (replaceTop u s) p - perturb (replaceTop u t) p =
      (s-t)*p.coeff (2*r) := by
    unfold perturb
    rw [← sum_sub_distrib, sum_eq_single (Fin.last (2*r))]
    · simp [replaceTop, sub_mul]
    · intro j _ h
      simp [replaceTop,h]
    · simp
  change _ + η*perturb (replaceTop u s) p = _ + η*perturb (replaceTop u t) p + _
  linear_combination η*e

theorem mass_test {r : ℕ} (hr : 0<r) {x w : Fin r → ℝ} {z s H R M : ℝ}
    {u : Fin (2*r+1) → ℝ} (d : Data x w z s H R M u)
    (norm : functional x w u s 1=1) (q : ℝ[X]) (deg : q.natDegree ≤ r) :
    (d.rep.factor / d.rep.Q.eval z)*(q.eval z)^2 ≤ functional x w u s (q^2) := by
  obtain ⟨y,pw,a,_,e,wp,_,wa,_,mom⟩ := ClusterRealNodes.anchoredRecovery hr d.rep.monic
    d.rep.degreeQ _ norm d.rep.positive z d.rep.factor d.rep.reproduce
  rw [mom (q^2) (by rw [natDegree_pow]; omega), ←wa, ←e, mul_comm]
  simp only [eval_pow]
  exact single_le_sum (fun i _=>mul_nonneg (sq_nonneg (q.eval (y i))) (wp i).le) (mem_univ a)

theorem variation {r : ℕ} (hr : 0<r) {x w : Fin r→ℝ} {z η H R M s t : ℝ}
    {u : Fin (2*r+1)→ℝ} (ds : Data x w z η H R M (replaceTop u s))
    (dt : Data x w z η H R M (replaceTop u t)) (hp : 0<η)
    (hn : functional x w (replaceTop u s) η 1=1) :
    ds.rep.factor/ds.rep.Q.eval z-dt.rep.factor/dt.rep.Q.eval z ≤
      M*massScale x w z*|s-t| := by
  let Q := dt.rep.Q
  have comp := mass_test hr ds hn Q dt.rep.degreeQ.le
  have eq₁ := functional_top x w u s t η (Q^2)
  have lead := (dt.rep.monic.pow 2).coeff_natDegree
  rw [natDegree_pow,dt.rep.degreeQ] at lead

  change (Q^2).coeff (2*r)=1 at lead
  rw [lead,mul_one] at eq₁
  have base : functional x w (replaceTop u t) η (Q^2) =
      dt.rep.factor/dt.rep.Q.eval z * (Q.eval z)^2 := by

    have E := dt.energy
    simpa [functional, Q,eval_pow] using E.symm
  rw [eq₁,base] at comp
  apply (mul_le_mul_iff_of_pos_right dt.query_sq_pos).mp
  calc
    _ ≤ η*(s-t) := by dsimp [Q] at comp; linarith
    _ ≤ η*|s-t| := mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right dt.leverage (abs_nonneg (s-t))
      nlinarith only [h]




theorem crossing {r : ℕ} (hr : 0<r) (x w : Fin r→ℝ) (z η H R M p q a : ℝ)
    (u : Fin (2*r+1)→ℝ) (hpq : p≤q) (hη : 0<η) (hm : 0≤M*massScale x w z)
    (norm : ∀ s ∈ Icc p q, functional x w (replaceTop u s) η 1=1)
    (make : ∀ s ∈ Icc p q, Nonempty (Data x w z η H R M (replaceTop u s)))
    (low : ∀ d : Data x w z η H R M (replaceTop u p), d.rep.factor/d.rep.Q.eval z ≤ a)
    (high : ∀ d : Data x w z η H R M (replaceTop u q), a ≤ d.rep.factor/d.rep.Q.eval z) :
    ∃ s ∈ Icc p q, ∃ d : Data x w z η H R M (replaceTop u s),
      d.rep.factor/d.rep.Q.eval z = a := by
  classical
  let d := fun s hs => Classical.choice (make s hs)
  let f (s : ℝ) := if hs : s ∈ Icc p q then (d s hs).rep.factor/(d s hs).rep.Q.eval z else 0
  have eqn s hs : f s = (d s hs).rep.factor/(d s hs).rep.Q.eval z := dif_pos hs
  have lip : LipschitzOnWith ⟨_,hm⟩ f (Icc p q) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq,Real.dist_eq,eqn s hs,eqn t ht]
    apply abs_le.mpr
    have one := variation hr (d s hs) (d t ht) hη (norm s hs)
    have two := variation hr (d t ht) (d s hs) hη (norm t ht)
    rw [abs_sub_comm t s] at two
    exact ⟨by change -(M*massScale x w z*|s-t|) ≤ _; linarith only [two],one⟩
  have bounds : a ∈ Icc (f p) (f q) := by
    rw [eqn p (left_mem_Icc.mpr hpq),eqn q (right_mem_Icc.mpr hpq)]
    exact ⟨low _,high _⟩
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc hpq lip.continuousOn bounds
  exact ⟨s,hs,d s hs,(eqn s hs).symm.trans h⟩

theorem profile_secant {β p q : ℝ} (hb : 0<β) (p0 : 0≤p) (pq : p≤q) (q2 : q≤2) :
    β*(q-p)/(1+2*β)^2 ≤ profile (β*q) - profile (β*p) := by
  have pp : 0<1+β*p := by positivity
  have qp : 0≤q := p0.trans pq
  have qq : 0<1+β*q := by positivity
  have iden : profile (β*q) - profile (β*p) = β*(q-p)/((1+β*q)*(1+β*p)) := by
    unfold profile
    field_simp
    ring
  rw [iden]
  apply div_le_div_of_nonneg_left (mul_nonneg hb.le (sub_nonneg.mpr pq)) (mul_pos qq pp)
  rw [sq]
  apply mul_le_mul _ _ pp.le (by positivity)
  · nlinarith only [mul_le_mul_of_nonneg_left q2 hb.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (pq.trans q2) hb.le]



/-- The printed local completion, with equality at the specified atom after a
remote fraction cδ has been reserved. Constants precede all moving inputs. -/
theorem exact_reserved_recovery (r : ℕ) (hr : 0<r) (lo hi B c : ℝ)
    (hl : 0<lo) (lh : lo≤hi) (hc : 0≤c) :
    ∃ R A h : ℝ, 1≤R ∧ 0<A ∧ 0<h ∧ ∀ (x w : Fin r→ℝ) (z H β : ℝ)
      (u : Fin (2*r+1)→ℝ),
      Function.Injective x → (∀ i,z≠x i) → (∀ i,0<w i) → (∑ i,w i)=1 →
      0<H → H≤h → |z|≤H → (∀ i,|x i|≤H) → lo≤β → β≤hi →
      u 0=0 → (∀ j,|u j|≤B) →
      let δ := gapScale x w z*β
      ∃ s : ℝ, |s-1|≤A*H ∧ ∃ (y pw : Fin (r+1)→ℝ) (i₀ : Fin (r+1)),
        Function.Injective y ∧ y i₀=z ∧ (∀ i,0<pw i) ∧ (∑ i,pw i)=1 ∧
        (∀ i,|y i|≤R*H) ∧ 0<1-c*δ ∧ pw i₀=massScale x w z*profile β/(1-c*δ) ∧
        ∀ j : Fin (2*r+1), (∑ i,pw i*y i^j.val) =
          (∑ i,w i*x i^j.val)+δ*(if j=Fin.last (2*r) then s else u j) := by
  obtain ⟨R,M,h₀,hR,hM,hh₀,make⟩ := uniformPolynomial r hr (max 2 B) hi (lo/2) (2*hi)
    (by linarith [le_max_left (2:ℝ) B]) (hl.trans_le lh) (by positivity) (by linarith)
  let J := M+4*c*hi+1
  let A := J*(1+2*hi)^2/lo
  have hhi := hl.trans_le lh
  have Jp : 0<J := by dsimp [J]; positivity
  have Ap : 0<A := by dsimp [A]; positivity
  obtain ⟨h₁,p₁,b₁⟩ := radiusFor Ap.le (by norm_num : 0<(1/2:ℝ))
  obtain ⟨h₂,p₂,b₂⟩ := radiusFor (by positivity : 0≤2*c*hi) (by norm_num : 0<(1/2:ℝ))
  refine ⟨R,A,min h₀ (min (1/2) (min h₁ h₂)),hR,Ap,lt_min hh₀ (lt_min (by norm_num) (lt_min p₁ p₂)),?_⟩
  intro x w z H β u hx hz hw ws Hp Hs rz rx lb ub u0 uB
  dsimp only
  let δ := gapScale x w z*β
  let ω := massScale x w z
  have bp := hl.trans_le lb
  have op : 0<ω := Real.sqrt_pos.mp (evalBasis hr x w z hx hz hw).1
  have gp := harmonic_positive hr hx hz hw
  have dp : 0<δ := mul_pos gp bp
  have hsmall := Hs.trans (min_le_right ..)
  have hs₁ := b₁ H Hp.le ((hsmall.trans (min_le_right ..)).trans (min_le_left ..))
  have hs₂ := b₂ H Hp.le ((hsmall.trans (min_le_right ..)).trans (min_le_right ..))
  have AH := mul_pos Ap Hp
  let p := 1-A*H
  let q := 1+A*H
  have pi : (1/2:ℝ)≤p := by dsimp [p]; linarith
  have qi : q≤2 := by dsimp [q]; linarith
  have p1 : p≤1 := by dsimp [p]; linarith
  have q1 : 1≤q := by dsimp [q]; linarith
  have pq := p1.trans q1
  have gr := ClusterRemoteTools.smallGap hr x w z H hx hz hw ws rx rz
    (by linarith only [hsmall.trans (min_le_left _ _)])
  have tau : c*δ ≤ (2*c*hi)*H := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul gr ub bp.le (by positivity)) hc
    dsimp only [δ]
    linarith only [h]
  have τp : 0≤c*δ := mul_nonneg hc dp.le
  have τh := tau.trans hs₂
  have den : 0<1-c*δ := by linarith only [τh]
  have φp : 0≤profile β := by unfold profile; positivity
  have φ1 : profile β≤1 := by unfold profile; apply (div_le_one (by positivity)).2; linarith
  have hzlast : (0 : Fin (2*r+1)) ≠ Fin.last (2*r) := by
    intro e; have hh := congrArg Fin.val e; simp at hh; omega
  have norm (s : ℝ) : functional x w (replaceTop u s) δ 1=1 := by
    simpa [ws,replaceTop,hzlast,u0] using rawMoments x w (replaceTop u s) δ (0:Fin (2*r+1))
  have rat : δ/gapScale x w z=β := by dsimp [δ]; field_simp
  have choices (s) (hs : s∈Icc p q) : Nonempty (Data x w z δ H R M (replaceTop u s)) := by
    have s0 : 0≤s := (by norm_num : (0:ℝ)≤1/2).trans (pi.trans hs.1)
    apply make x w z δ H (replaceTop u s) hx hz hw ws Hp (Hs.trans (min_le_left ..)) rz rx
    · simp [replaceTop,hzlast,u0]
    · intro j; by_cases h : j=Fin.last (2*r)
      · simpa only [replaceTop,if_pos h,abs_of_nonneg s0] using (hs.2.trans qi).trans (le_max_left 2 B)
      · simpa only [replaceTop,if_neg h] using (uB j).trans (le_max_right 2 B)
    · exact dp.le
    · rwa [rat]
    · rw [rat]; simp only [replaceTop,if_true]
      have h := mul_le_mul lb (pi.trans hs.1) (by norm_num : (0:ℝ) ≤ 1/2) bp.le
      linarith only [h]
    · rw [rat]; simp only [replaceTop,if_true]
      have h := mul_le_mul ub (hs.2.trans qi) s0 hhi.le
      linarith only [h]
  have gain : J*H ≤ β*(A*H)/(1+2*β)^2 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      J*H*(1+2*β)^2 ≤ J*H*(1+2*hi)^2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg Jp.le Hp.le)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = lo*(A*H) := by dsimp [A]; field_simp; ring
      _ ≤ β*(A*H) := mul_le_mul_of_nonneg_right lb AH.le
  have lowgap : J*H ≤ profile β-profile (β*p) := by
    have L := profile_secant bp (p:=p) (q:=1) ((by norm_num : (0:ℝ)≤1/2).trans pi) p1 (by norm_num)
    simpa [p] using (gain.trans (by simpa [p] using L) :
      J*H ≤ profile (β*1)-profile (β*p))
  have highgap : J*H ≤ profile (β*q)-profile β := by
    have L := profile_secant bp (p:=1) (q:=q) zero_le_one q1 qi
    exact gain.trans (by simpa [q] using L)
  have lower_target : profile β ≤ profile β/(1-c*δ) := by
    apply (le_div_iff₀ den).2
    nlinarith only [mul_nonneg φp τp]
  have upper_target : profile β/(1-c*δ) ≤ profile β+4*c*hi*H := by
    apply (div_le_iff₀ den).2
    have a := mul_le_mul_of_nonneg_right φ1 τp
    have b := mul_le_mul_of_nonneg_left τh (by positivity : 0≤4*c*hi*H)
    nlinarith only [a,b,tau]
  have near (s : ℝ) (d : Data x w z δ H R M (replaceTop u s)) :
      |d.rep.factor/d.rep.Q.eval z-ω*profile (β*s)| ≤ M*ω*H := by
    simpa [rat,replaceTop,ω] using d.near
  have Jlow : M*H ≤ J*H := by
    apply mul_le_mul_of_nonneg_right _ Hp.le
    dsimp [J]; linarith [mul_nonneg hc hhi.le]
  have Jhi : M*H+4*c*hi*H ≤ J*H := by dsimp [J]; nlinarith only [Hp.le]
  obtain ⟨s,hs,d,da⟩ := crossing hr x w z δ H R M p q (ω*profile β/(1-c*δ)) u pq dp
    (mul_nonneg hM.le op.le) (fun s _ => norm s) choices
    (fun d => by
      have a := (abs_le.mp (near p d)).2
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left (show profile (β*p)+M*H ≤ profile β/(1-c*δ) by
        linarith only [Jlow,lowgap,lower_target]) op.le
      nlinarith only [a,h])
    (fun d => by
      have a := (abs_le.mp (near q d)).1
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left (show profile β/(1-c*δ) ≤ profile (β*q)-M*H by
        linarith only [Jhi,highgap,upper_target]) op.le
      nlinarith only [a,h])
  obtain ⟨y,pw,i,yi,iz,wp,ms,wi,roots,mom⟩ := ClusterRealNodes.anchoredRecovery hr d.rep.monic
    d.rep.degreeQ _ (norm s) d.rep.positive z d.rep.factor d.rep.reproduce
  refine ⟨s,abs_le.mpr ⟨by have := hs.1; dsimp [p] at this; linarith,
    by have := hs.2; dsimp [q] at this; linarith⟩,y,pw,i,yi,iz,wp,ms,?_,den,wi.trans da,?_⟩
  · intro j; by_cases e : j=i
    · rw [e,iz]; exact rz.trans (by nlinarith only [mul_le_mul_of_nonneg_right hR Hp.le])
    · exact d.root_radius _ (roots j e)
  · intro j; have h := mom (X^j.val) (by rw [natDegree_X_pow]; omega)
    rw [rawMoments] at h
    simpa only [eval_pow,eval_X,mul_comm (pw _) _,replaceTop,δ] using h.symm




/-- The reading estimate for every bounded positive quadrature with the exact
lower moments and leading moment produced by exact_reserved_recovery. -/
theorem exact_quadrature_reading {r : ℕ} (hr : 0<r) (g : ℕ→ℝ→ℝ)
    (R Z B A L : ℝ) (rp : 0<R) (zp : 0≤Z) (an : 0≤A) (l1 : 1≤L)
    (dg : KernelMoving.chain (2*r) g R) (gb : ∀y∈Icc (-R) R,|g (2*r) y|≤Z) :
    ∃ K h : ℝ, 0<K ∧ 0<h ∧ ∀ (H δ s : ℝ) (u : Fin (2*r+1)→ℝ)
      (x w : Fin r→ℝ) (k : ℕ) (y pw : Fin k→ℝ),
      0<H → H≤h → 0≤δ → |s-1|≤A*H → (∀j,|u j|≤B) →
      Function.Injective x → (∀i,|x i|≤H) → (∀i,0≤pw i) → (∀i,|y i|≤L*H) →
      (∀j : Fin (2*r+1), ClusterReadings.lawEval pw y (fun t=>t^j.val) -
        ClusterReadings.lawEval w x (fun t=>t^j.val)=δ*replaceTop u s j) →
      ∀ ω : ℝ, (∀t,|t|≤L*H → |g (2*r) t-g (2*r) 0|≤ω) →
        |ClusterReadings.lawEval pw y (g 0)-ClusterReadings.lawEval w x (g 0)-
         δ*(∑ j : Fin (2*r+1), (g j.val 0 / j.val.factorial)*replaceTop u 1 j)| ≤
         K*(δ*(H+ω)) := by
  let U := max B (1+A)
  have Un : 0≤U := (by linarith : 0≤1+A).trans (le_max_right ..)
  have Lp : 0<L := lt_of_lt_of_le zero_lt_one l1
  obtain ⟨C,h₀,Cp,hp,run⟩ := KernelTransfer.raw_reading_transfer hr g R Z U rp zp Un dg gb
  let t (j : Fin (2*r+1)) := g j.val 0 / j.val.factorial
  let T := |t (Fin.last (2*r))|
  refine ⟨C*L+T*A,min 1 (h₀/L),add_pos_of_pos_of_nonneg (mul_pos Cp Lp) (mul_nonneg (abs_nonneg _) an),
    lt_min zero_lt_one (div_pos hp Lp),?_⟩
  intro H δ s u x w k y pw Hpos Hs dp sb ub hx rx wp ry mom ω modg
  have LHp := mul_pos Lp Hpos
  have H1 := Hs.trans (min_le_left ..)
  have LHs := (le_div_iff₀ Lp).mp (Hs.trans (min_le_right ..))
  have HL : H≤L*H := by nlinarith only [mul_le_mul_of_nonneg_right l1 Hpos.le]
  have AHH := mul_le_mul_of_nonneg_left H1 an
  have bounded j : |replaceTop u s j|≤U := by
    by_cases e : j=Fin.last (2*r)
    · rw [replaceTop,if_pos e]
      apply le_trans _ (le_max_right B (1+A))
      have ab := abs_le.mp sb
      exact abs_le.mpr ⟨by linarith [ab.1],by linarith [ab.2]⟩
    · exact (show |replaceTop u s j|=|u j| by simp [replaceTop,e]) ▸ (ub j).trans (le_max_left ..)
  have er := run (L*H) LHp (by linarith only [LHs]) x w hx (fun i=>(rx i).trans HL)
    k y pw wp ry δ (replaceTop u s) dp bounded mom ω modg
  let E := ClusterReadings.lawEval pw y (g 0)-ClusterReadings.lawEval w x (g 0)
  let jet (v : ℝ) := ∑ j, t j*replaceTop u v j
  change |E-δ*jet s|≤C*(δ*(L*H+ω)) at er
  have diff : jet s-jet 1=t (Fin.last (2*r))*(s-1) := by
    dsimp only [jet]
    rw [←sum_sub_distrib,sum_eq_single (Fin.last (2*r))]
    · simp [replaceTop,mul_sub]
    · intro j _ e; simp [replaceTop,e]
    · simp
  have swing : |δ*(jet s-jet 1)| ≤ δ*T*(A*H) := by
    rw [diff,abs_mul,abs_of_nonneg dp,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sb (abs_nonneg _)) dp).trans_eq (by ring)
  have wn : 0≤ω := (abs_nonneg _).trans (modg 0 (by simpa using LHp.le))
  change |E-δ*jet 1| ≤ _
  rw [show E-δ*jet 1=(E-δ*jet s)+δ*(jet s-jet 1) by ring]
  apply (abs_add_le _ _).trans ((add_le_add er swing).trans _)
  have lo := mul_le_mul_of_nonneg_right l1 (mul_nonneg (mul_nonneg Cp.le dp) wn)
  have rem := mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg (t (Fin.last (2*r)))) an) dp) wn
  dsimp only [T]
  nlinarith only [lo,rem]

end Round7SharpAnchor
