import KernelBarrier
import ClusterReadings
open Set Finset Polynomial KernelMoving KernelBarrier
open scoped BigOperators
noncomputable section
namespace KernelSurrogate

/-- A measured C^(2r) channel is replaced by its confluent polynomial at the
reference nodes. The residual carries a squared nodal factor pointwise and the
modulus of the highest derivative; the coefficient error is uniform in all gaps. -/
theorem surrogate {r} (hr : 0<r) (g : ℕ→ℝ→ℝ) (R B : ℝ) (rp : 0<R) (bp : 0≤B)
    (dg : chain (2*r) g R) (gb : ∀y∈Icc (-R) R,|g (2*r) y|≤B) :
    ∃K h : ℝ,0<K ∧ 0<h ∧ ∀ H : ℝ,0<H → H≤h → ∀V : Finset ℝ, V.card=r →
    (∀y∈V,|y|≤H) → ∃p : ℝ[X],p.natDegree≤2*r ∧ p.coeff (2*r)=top (2*r) g ∧
    (∀m,m≤2*r → |p.coeff m-g m 0/m.factorial|≤K*H) ∧ (∀y∈V,p.eval y=g 0 y) ∧
    ∀ω : ℝ,(∀y,|y|≤H → |g (2*r) y-g (2*r) 0|≤ω) → ∀z,|z|≤H →
       |g 0 z-p.eval z|≤ω*((Lagrange.nodal V id).eval z)^2 := by
  let F : ℝ := (2*r).factorial
  let t:=top (2*r) g
  let K:=1+2*B+|t| *(2*F)
  have fp : 0<F := by dsimp [F]; positivity
  refine ⟨K,min R (1/2),by dsimp [K]; positivity,lt_min rp (by norm_num),?_⟩
  intro H hp hs V vc hv
  have rH:=hs.trans (min_le_left ..)
  have h2 : 2*H≤1 := by linarith only [hs.trans (min_le_right ..)]
  obtain ⟨q,dq,qv,qd,qb⟩:=scalar_column hr g R B H dg bp gb hp rH h2 V vc hv
  let W:=(Lagrange.nodal V id)^2
  let p:=q+C t*W
  have mon : (Lagrange.nodal V id).Monic := Lagrange.nodal_monic
  have Wm : W.Monic:=mon.pow 2
  have wd : W.natDegree=2*r := by simp [W,mon.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have wt : W.coeff (2*r)=1 := by rw [←wd,coeff_natDegree]; exact Wm
  have pt : p.coeff (2*r)=t := by simp [p,coeff_C_mul,wt,coeff_eq_zero_of_natDegree_lt dq]
  refine ⟨p,(natDegree_add_le ..).trans (max_le dq.le ((natDegree_C_mul_le ..).trans wd.le)),pt,?_,?_,?_⟩
  · intro m hm
    rcases eq_or_lt_of_le hm with rfl|hm
    · have kp : 0≤K := by dsimp [K]; positivity
      simpa only [pt,t,top,sub_self,abs_zero] using (mul_nonneg kp hp.le)
    · have wb:=ClusterCardinal.nodal_square_coeff hr hp.le V vc hv m hm
      have po:=pow_le_of_le_one (show 0≤2*H by positivity) h2 (show 2*r-m≠0 by omega)
      have fac : 1≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
      have wb': |W.coeff m|≤2*H*F :=
        wb.trans ((div_le_self (by positivity) fac).trans (mul_le_mul_of_nonneg_right po fp.le))
      rw [show p.coeff m-g m 0/m.factorial=(q.coeff m-g m 0/m.factorial)+t*W.coeff m by simp [p,coeff_C_mul]; ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      apply (add_le_add (qb m hm) (mul_le_mul_of_nonneg_left wb' (abs_nonneg _))).trans
      dsimp only [K]; nlinarith only [hp]
  · intro y hy
    have nz : (Lagrange.nodal V id).eval y=0 := Lagrange.eval_nodal_at_node (v:=id) hy
    simp [p,W,nz,qv y hy]
  · intro ω og z hz
    let P:=(Lagrange.nodal V id).eval z
    have pe : p.eval z=q.eval z+t*P^2 := by simp [p,W,P]
    by_cases atV : z∈V
    · have nz : P=0 := Lagrange.eval_nodal_at_node (v:=id) atV
      change |g 0 z-p.eval z|≤ω*P^2
      simp [pe,nz,qv z atV]
    · have sub:Icc (-H) H⊆Icc (-R) R:=Icc_subset_Icc (neg_le_neg rH) rH
      obtain ⟨y,hy,eqn⟩:=ClusterLocalHermite.hermite_remainder hr g (fun j hj s sh=>dg j hj s (sub sh))
        V vc atV (fun y hy=>abs_le.mp (hv y hy)) (abs_le.mp hz) q dq
        (fun y vy=>(qv y vy).symm) (fun y vy=>(qd y vy).symm)
      change g 0 z-q.eval z=P^2*g (2*r) y/(2*r).factorial at eqn
      have e : g 0 z-p.eval z=(g (2*r) y-g (2*r) 0)/(2*r).factorial *P^2 := by
        rw [pe]; dsimp only [t,top]; linear_combination eqn
      rw [e,abs_mul,abs_of_nonneg (sq_nonneg P),abs_div,abs_of_pos (by positivity : 0<((2*r).factorial:ℝ))]
      exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos (2*r))).trans
        (og y (abs_le.mpr hy))) (sq_nonneg _)

end KernelSurrogate