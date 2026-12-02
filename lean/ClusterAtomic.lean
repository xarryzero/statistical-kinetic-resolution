import ClusterGram
import ClusterRealNodes

/-! Selected MIT-licensed proofs from Kaizhe Zhang, kinetic-rate-resolution v1.0.0, T2Primal.lean. Namespaces adapted for this private collaboration. -/
open Finset Polynomial Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace ClusterAtomic

open ClusterGram

theorem cardinalIdentity {r : ℕ} (x w : Fin r → ℝ) (hx : Function.Injective x)
    (hw : ∀ i, 0<w i) (i : Fin r) :
    Lagrange.basis univ x i = C (Real.sqrt (w i)) * basisLower x w i := by
  classical
  have he : Lagrange.basis univ x i = C (ClusterCardinal.slope x i)⁻¹ * R x i := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,R,factors,ClusterCardinal.slope,prod_mul_distrib,
       ←map_prod,Finset.prod_inv_distrib]
  rw [he,basisLower,←mul_assoc,←map_mul]
  congr 2
  field_simp [(Real.sqrt_pos.mpr (hw i)).ne',ClusterCardinal.slope_ne_zero hx i]

/-- Full span of the physical normalized polynomials at any distinct nodes. -/
theorem span {r : ℕ} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (hx : Function.Injective x)
    (hz : ∀ i,z ≠ x i) (hw : ∀ i, 0<w i) (p : ℝ[X]) (dp : p.natDegree ≤ r) :
    ∃ (b : Fin (r+1) → ℝ), p = C (b 0)*basisLast x w z + ∑ i, C (b i.succ)*basisLower x w i := by
  classical
  let N := P x
  have hn : N.Monic := Lagrange.nodal_monic
  have nd : N.natDegree = r := by
    change (Lagrange.nodal univ x).natDegree=r
    simp [Lagrange.natDegree_nodal]
  have dl : (p %ₘ N).degree < ((univ : Finset (Fin r)).card : WithBot ℕ) := by
    have hlt := degree_modByMonic_lt p hn
    rw [degree_eq_natDegree hn.ne_zero,nd] at hlt
    simpa using hlt
  have he := Lagrange.eq_interpolate (f:=p %ₘ N) hx.injOn dl
  have dq : (p /ₘ N).natDegree=0 := by rw [natDegree_divByMonic _ hn,nd]; omega
  let b := (p /ₘ N).coeff 0
  have hq : (p /ₘ N)=C b := eq_C_of_natDegree_eq_zero dq
  have hs : signedD x w z ≠ 0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) (evalBasis hr x w z hx hz hw).1.ne'
  refine ⟨Fin.cons (b*signedD x w z) (fun i => (p %ₘ N).eval (x i)*Real.sqrt (w i)),?_⟩
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [add_comm]
  calc
    p = (p %ₘ N)+N*C b := by rw [← hq]; exact (modByMonic_add_div p hn).symm
    _ = _ := by
      congr 1
      · conv_lhs => rw [he,Lagrange.interpolate_apply]
        apply sum_congr rfl
        intro i _
        rw [cardinalIdentity x w hx hw i,map_mul,mul_assoc]
      · unfold basisLast
        simp [N,hs,←mul_assoc,←map_mul,mul_comm,mul_left_comm,mul_assoc]

def axis {r} (x w : Fin r → ℝ) (z : ℝ) : Fin (r+1) → ℝ[X] :=
  Fin.cons (basisLast x w z) (basisLower x w)

def combination {r} (x w : Fin r → ℝ) (z : ℝ) (b : Fin (r+1) → ℝ) :=
  ∑ i, C (b i)*axis x w z i

def G {r} (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1) → ℝ) (η : ℝ) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  fun i j => functional x w u η (axis x w z i * axis x w z j)

def e {r} (x w : Fin r → ℝ) (z : ℝ) : Fin (r+1) → ℝ := Fin.cons 1 (v x w z)

theorem evalCombination {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (hx : Function.Injective x)
    (hz : ∀ i, z≠x i) (hw : ∀ i, 0<w i) (b : Fin (r+1) → ℝ) :
    Real.sqrt (ClusterCardinal.massScale x w z) * (combination x w z b).eval z = dotProduct b (e x w z) := by
  obtain ⟨_,bl,bt,_⟩ := evalBasis hr x w z hx hz hw
  simp only [combination,eval_finset_sum,eval_mul,eval_C,Finset.mul_sum,dotProduct]
  apply sum_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => simpa [axis,e,mul_comm,mul_assoc,mul_left_comm] using congrArg (b 0 * ·) bt
  | succ j => simpa [axis,e,mul_comm,mul_assoc,mul_left_comm] using congrArg (b j.succ * ·) (bl j)

theorem gramCombination {r} (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1) → ℝ) (η : ℝ)
    (b h : Fin (r+1) → ℝ) :
    functional x w u η (combination x w z h * combination x w z b) =
      dotProduct h ((G x w z u η).mulVec b) := by
  let L := functional x w u η
  have sc (a : ℝ) (p : ℝ[X]) : L (C a*p) = a*L p := by
    simpa [Polynomial.smul_eq_C_mul] using L.map_smul a p
  simp only [combination,sum_mul,mul_sum,map_sum,dotProduct,Matrix.mulVec,G]
  conv_lhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show (C (h i)*axis x w z i)*(C (b j)*axis x w z j) =
    C (h i*b j) * (axis x w z i * axis x w z j) by rw [map_mul]; ring]
  change L _ = _
  rw [sc]
  ring

/-- Produce a monic scalar reproducing polynomial and the actual anchor/Gram ratios
from a normalized matrix solution. The polynomial is exhibited in its moving root basis. -/
structure Reproducer {r} (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1) → ℝ) (η : ℝ)
    (b : Fin (r+1) → ℝ) where
  Q : ℝ[X]
  factor : ℝ
  coef : Fin r → ℝ
  monic : Q.Monic
  degreeQ : Q.natDegree = r
  expansion : Q = P x + ∑ i, C (coef i)*R x i
  coef_eq : ∀ i, coef i = b i.succ / b 0 * scale x w z i
  positive : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0<functional x w u η (p^2)
  reproduce : ∀ p : ℝ[X], p.natDegree ≤ r → functional x w u η (Q*p) = factor*p.eval z
  query : Q.eval z ≠ 0
  weight : factor/Q.eval z = ClusterCardinal.massScale x w z / dotProduct (e x w z) b
  leverage : η/(Q.eval z)^2 = η/ClusterCardinal.gapScale x w z * (b 0/dotProduct (e x w z) b)^2 * ClusterCardinal.massScale x w z

theorem fromNormalized {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1) → ℝ)
    (η : ℝ) (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i, 0<w i)
    (b : Fin (r+1) → ℝ) (b0 : b 0 ≠ 0)
    (eqn : (G x w z u η).mulVec b = e x w z) (den : dotProduct (e x w z) b ≠ 0)
    (pd : ∀ h : Fin (r+1) → ℝ, h ≠ 0 → 0 < dotProduct h ((G x w z u η).mulVec h)) :
    Nonempty (Reproducer x w z u η b) := by
  classical
  let d := signedD x w z
  let g := Real.sqrt (ClusterCardinal.massScale x w z)
  let E := dotProduct (e x w z) b
  let L := functional x w u η
  let A i := b (Fin.succ i)/b 0 * scale x w z i
  let Z := ∑ i, C (A i) * R x i
  let Q := P x + Z
  have gp : 0<g := (evalBasis hr x w z hx hz hw).1
  have d0 : d ≠ 0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) gp.ne'
  have g2 : g^2 = ClusterCardinal.massScale x w z := Real.sq_sqrt (Real.sqrt_pos.mp gp).le
  have d2 : d^2 = ClusterCardinal.gapScale x w z := by simp only [d,signedD,ClusterCardinal.gapScale,mul_pow,g,Real.sq_sqrt (Real.sqrt_pos.mp gp).le]
  have mP : (P x).Monic := Lagrange.nodal_monic
  have dP : (P x).natDegree=r := by change (Lagrange.nodal univ x).natDegree = _; simp [Lagrange.natDegree_nodal]
  have dZ : Z.degree < (P x).degree := by
    apply (degree_le_natDegree).trans_lt
    rw [degree_eq_natDegree mP.ne_zero,dP]
    have dz : Z.natDegree ≤ r-1 := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => by
      apply (natDegree_C_mul_le _ _).trans
      change (Lagrange.nodal (univ.erase i) x).natDegree ≤ _
      simp [Lagrange.natDegree_nodal,card_erase_of_mem])
    exact_mod_cast (show Z.natDegree < r by omega)
  have qrep : Q = C (d/b 0) * combination x w z b := by
    rw [combination,Fin.sum_univ_succ,mul_add,Finset.mul_sum]
    change P x + Z = _ + _
    congr 1
    · simp only [axis,Fin.cons_zero,basisLast]
      rw [← mul_assoc,← map_mul,← mul_assoc,← map_mul]
      change P x = C (d / b 0 * b 0 * d⁻¹) * P x
      simp [b0,d0]
    · apply sum_congr rfl
      intro i _
      simp only [axis,Fin.cons_succ,basisLower]
      rw [← mul_assoc,← map_mul,← mul_assoc,← map_mul]
      congr 2
      dsimp only [A,scale,d]
      ring
  have val : Q.eval z = (d/b 0)*E/g := by
    have ev := evalCombination hr x w z hx hz hw b
    rw [dotProduct_comm] at ev
    change g*_ = E at ev
    rw [qrep,eval_mul,eval_C]
    rw [← ev]
    field_simp [gp.ne']
    ring
  have mq : Q.Monic := by change (P x+Z).leadingCoeff=1; rw [leadingCoeff_add_of_degree_lt' dZ]; exact mP
  have dq : Q.natDegree=r := by rw [show Q.natDegree=(P x).natDegree by exact natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt dZ),dP]
  have qNonzero : Q.eval z ≠ 0 := by rw [val]; exact div_ne_zero (mul_ne_zero (div_ne_zero d0 b0) den) gp.ne'
  refine ⟨⟨Q,(d/b 0)*g,A,mq,dq,rfl,fun _ => rfl,?_,?_,qNonzero,?_,?_⟩⟩
  · intro p nz dp
    obtain ⟨h,hp⟩ := span hr x w z hx hz hw p dp
    have hp' : p = combination x w z h := by simpa [combination,Fin.sum_univ_succ,axis] using hp
    have nh : h ≠ 0 := by intro eq; apply nz; simp [hp',eq,combination]
    simpa only [hp',pow_two,gramCombination] using pd h nh
  · intro p dp
    obtain ⟨h,hp⟩ := span hr x w z hx hz hw p dp
    have hp' : p = combination x w z h := by simpa [combination,Fin.sum_univ_succ,axis] using hp
    have evalh := evalCombination hr x w z hx hz hw h
    rw [hp',qrep,mul_assoc,mul_comm (combination x w z b),←Polynomial.smul_eq_C_mul,map_smul,gramCombination,eqn,← evalh]
    change (d/b 0)*(g*_) = ((d/b 0)*g)*_
    ring
  · rw [val,← g2]
    change (d/b 0)*g / ((d/b 0)*E/g) = g^2/E
    field_simp [d0,b0,gp.ne',den]; ring
  · rw [val,← g2,← d2]
    change η/((d/b 0)*E/g)^2 = η/d^2*(b 0/E)^2*g^2
    field_simp [d0,b0,gp.ne',den]; ring


/-- Recover distinct real roots and their exact monic factorization from positivity. -/
theorem nodalFactorization {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1) → ℝ)
    (η : ℝ) (b : Fin (r+1) → ℝ) (W : Reproducer x w z u η b) (ws : ∑ i,w i=1) (u0 : u 0=0) :
    ∃ V : Finset ℝ, V.card = r ∧ W.Q = Lagrange.nodal V id ∧ z ∉ V := by
  classical
  have h1 : functional x w u η 1 = 1 := by
    simpa [ws,u0] using rawMoments x w u η (0 : Fin (2*r+1))
  obtain ⟨y,p,i,inj,anch,_,_,_,roots,_⟩ := ClusterRealNodes.anchoredRecovery hr W.monic W.degreeQ
    (functional x w u η) h1 W.positive z W.factor W.reproduce
  let V := (univ.erase i).image y
  have vc : V.card = r := by simp [V,card_image_of_injective _ inj,card_erase_of_mem]
  have vz (s : ℝ) (hs : s ∈ V) : W.Q.eval s = 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    exact roots j (ne_of_mem_erase hj)
  have nn : z ∉ V := fun h => W.query (vz _ h)
  refine ⟨V,vc,?_,nn⟩
  let N := Lagrange.nodal V id
  have mn : N.Monic := Lagrange.nodal_monic
  have dn : N.natDegree=r := by simp [N,Lagrange.natDegree_nodal,vc]
  apply Polynomial.eq_of_degree_le_of_eval_finset_eq V
  · rw [degree_eq_natDegree W.monic.ne_zero,W.degreeQ,vc]
  · rw [degree_eq_natDegree mn.ne_zero,dn,degree_eq_natDegree W.monic.ne_zero,W.degreeQ]
  · exact W.monic.trans mn.symm
  · intro s hs
    rw [vz s hs]
    exact (Lagrange.eval_nodal_at_node (v:=id) hs).symm


/-- Physical polynomial quantities used by both sides of the mass estimate. -/
structure Data {r} (x w : Fin r → ℝ) (z η H R M : ℝ) (u : Fin (2*r+1) → ℝ) where
  b : Fin (r+1) → ℝ
  rep : Reproducer x w z u η b
  V : Finset ℝ
  cardV : V.card = r
  poly_eq : rep.Q = Lagrange.nodal V id
  target_off : z ∉ V
  root_radius : ∀ y, rep.Q.eval y = 0 → |y| ≤ R*H
  knots : ∀ y ∈ V, |y| ≤ R*H
  query_sq_pos : 0 < (rep.Q.eval z)^2
  energy : (rep.factor / rep.Q.eval z) * (rep.Q.eval z)^2 =
    (∑ i, w i*(rep.Q.eval (x i))^2) + η*perturb u (rep.Q^2)
  gain : |perturb u (rep.Q^2) - u (Fin.last (2*r))| ≤ M*H
  leverage : η ≤ M*ClusterCardinal.massScale x w z*(rep.Q.eval z)^2
  near : |rep.factor / rep.Q.eval z - ClusterCardinal.massScale x w z *
    ClusterCardinal.profile (η/ClusterCardinal.gapScale x w z * u (Fin.last (2*r)))| ≤ M*ClusterCardinal.massScale x w z*H
  mass_le : rep.factor/rep.Q.eval z ≤ M*ClusterCardinal.massScale x w z

def UniformPolynomial : Prop := ∀ (r : ℕ), 0 < r → ∀ (B G lo hi : ℝ), 0 ≤ B → 0 < G →
    0 < lo → lo ≤ hi → ∃ R M H₀ : ℝ, 1 ≤ R ∧ 0 < M ∧ 0 < H₀ ∧
    ∀ (x w : Fin r → ℝ) (z η H : ℝ) (u : Fin (2*r+1) → ℝ),
      Function.Injective x → (∀ i,z≠x i) → (∀ i,0<w i) → (∑ i,w i)=1 →
      0 < H → H ≤ H₀ → |z| ≤ H → (∀ i, |x i| ≤ H) → u 0 = 0 → (∀ j, |u j| ≤ B) →
      0 ≤ η → η/ClusterCardinal.gapScale x w z ≤ G →
      lo ≤ η/ClusterCardinal.gapScale x w z * u (Fin.last (2*r)) →
      η/ClusterCardinal.gapScale x w z * u (Fin.last (2*r)) ≤ hi →
      Nonempty (Data x w z η H R M u)

theorem gain_bound {r} (hr : 0<r) (u : Fin (2*r+1) → ℝ) (V : Finset ℝ) (vc : V.card=r)
    (h B : ℝ) (hpos : 0≤h) (hsmall : 2*h≤1) (hv : ∀ y ∈ V, |y|≤h) (hu : ∀ m, |u m|≤B) :
    |perturb u ((Lagrange.nodal V id)^2)-u (Fin.last (2*r))| ≤ (2*r:ℕ)*(B*(2*(2*r).factorial))*h := by
  let W := (Lagrange.nodal V id)^2
  have hm : (Lagrange.nodal V id).Monic := Lagrange.nodal_monic
  have dw : W.natDegree=2*r := by simp [W,hm.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have last : W.coeff (2*r)=1 := by rw [← dw,coeff_natDegree]; exact hm.pow 2
  change |(∑ i, u i*W.coeff i)-u (Fin.last (2*r))| ≤ _
  rw [Fin.sum_univ_castSucc,Fin.val_last,last,mul_one,add_sub_cancel_right]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bnd (i : Fin (2*r)) : |W.coeff (i:ℕ)| ≤ 2*h*(2*r).factorial := by
    have ph := pow_le_of_le_one (show 0≤2*h by positivity) hsmall (show 2*r-(i:ℕ)≠0 by omega)
    have fp : 1 ≤ ((i:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (i:ℕ)
    exact (ClusterCardinal.nodal_square_coeff hr hpos V vc hv i i.isLt).trans ((div_le_self (by positivity) fp).trans
      (mul_le_mul_of_nonneg_right ph (by positivity)))
  calc
    _ ≤ ∑ _ : Fin (2*r), B*(2*h*(2*r).factorial) := sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hu _) (bnd i) (abs_nonneg _) ((abs_nonneg (u 0)).trans (hu 0)))
    _ = _ := by simp; ring


theorem uniformPolynomial : UniformPolynomial := by
  intro r hr B Γ lo hi hB hΓ hlo hhi
  obtain ⟨K,h,Kp,hp,solve⟩ := ClusterGram.uniformMeasuredSolution r hr B Γ lo hi hB hΓ.le hlo hhi
  have hip := hlo.trans_le hhi
  let A := 4*hi*K
  let R := 1+(r:ℝ)*A
  let gainC := ((2*r:ℕ):ℝ)*(B*(2*((2*r).factorial:ℝ)))*R
  let levC := Γ*(2*K)^2
  let M := 2 + K + gainC + levC
  have Ap : 0<A := by dsimp [A]; positivity
  have R1 : 1 ≤ R := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) Ap.le)
  have Rp : 0<R := zero_lt_one.trans_le R1
  have gn : 0 ≤ gainC := by dsimp [gainC]; positivity
  have ln : 0 ≤ levC := by dsimp [levC]; positivity
  have Kl : K ≤ M := by dsimp only [M]; linarith only [gn,ln]
  have Ml : (2:ℝ) ≤ M := by dsimp only [M]; linarith only [Kp,gn,ln]
  have Mp : 0 < M := (by norm_num : (0:ℝ)<2).trans_le Ml
  refine ⟨R,M,min h (1/(2*R)),R1,Mp,lt_min hp (one_div_pos.mpr (by positivity)),?_⟩
  intro x w z η H u hx hz hw ws hH hs hZ hX u0 hu hη hγ hal hau
  let γ := η/ClusterCardinal.gapScale x w z
  have ωp := Real.sqrt_pos.mp (evalBasis hr x w z hx hz hw).1
  have γn : 0 ≤ γ := div_nonneg hη (ClusterCardinal.harmonic_positive hr hx hz hw).le
  obtain ⟨b,eqn,bl,bu,ed,ea,pd⟩ := solve x w z η H u hH.le (hs.trans (min_le_left _ _))
    hX hZ hx hz hw hu (by rwa [abs_of_nonneg γn]) hal hau
  let E := dotProduct (e x w z) b
  have Epos : 0 < E := (by norm_num : (0:ℝ)<1/2).trans_le ed
  have bp : 0<b 0 := (one_div_pos.mpr (by positivity : 0<2*hi)).trans_le bl
  obtain ⟨W⟩ := fromNormalized hr x w z u η hx hz hw b bp.ne' eqn Epos.ne' pd
  obtain ⟨V,vc,poly,off⟩ := nodalFactorization hr x w z u η b W ws u0
  have coeff (i) : |W.coef i| ≤ A*H := by
    rw [W.coef_eq,abs_mul,abs_div,abs_of_pos bp]
    have ratio : |b i.succ|/b 0 ≤ K*(2*hi) := by
      apply (div_le_iff₀ bp).mpr
      have s₀ := (div_le_iff₀ (by positivity : 0<2*hi)).mp bl
      calc
        _ ≤ K := bu _
        _ ≤ K*(2*hi)*b 0 := by nlinarith only [mul_le_mul_of_nonneg_left s₀ Kp.le]
    have ss := (scaleBound hr x w z H hx hz hw hX hZ).2 i
    calc
      _ ≤ (K*(2*hi))*(2*H) := mul_le_mul ratio ss (abs_nonneg _) (by positivity)
      _ = A*H := by dsimp only [A]; ring
  have root (y : ℝ) (h0 : W.Q.eval y=0) : |y| ≤ R*H := by
    apply physicalRootRadius x hr W.coef H A hX coeff y
    simpa [W.expansion,eval_finset_sum] using h0
  have kv (y : ℝ) (hy : y∈V) : |y|≤R*H := root y (poly ▸ Lagrange.eval_nodal_at_node (v:=id) hy)
  have sm := (le_div_iff₀ (by positivity : 0<2*R)).mp (hs.trans (min_le_right _ _))
  let ρ := W.factor/W.Q.eval z
  have wl : ρ = ClusterCardinal.massScale x w z * E⁻¹ := by simpa [ρ,E,div_eq_mul_inv] using W.weight
  have ed' : 1/2 ≤ E := ed
  have i2 : E⁻¹ ≤ 2 := by
    rw [←one_div,div_le_iff₀ Epos]
    linarith only [ed']
  have rhoBound : ρ ≤ M*ClusterCardinal.massScale x w z := by
    rw [wl,mul_comm]
    exact mul_le_mul_of_nonneg_right (i2.trans Ml) ωp.le
  have qpos := sq_pos_of_ne_zero W.query
  refine ⟨⟨b,W,V,vc,poly,off,root,kv,qpos,?_,?_,?_,?_,rhoBound⟩⟩
  · have sq := W.reproduce W.Q W.degreeQ.le
    change (∑ i,w i*(W.Q*W.Q).eval (x i)) + η*perturb u (W.Q*W.Q) = _ at sq
    simp only [pow_two]
    simp only [eval_mul] at sq
    rw [sq]
    field_simp [W.query]; ring
  · rw [poly]
    have bx := gain_bound hr u V vc (R*H) B (by positivity) (by nlinarith only [sm]) kv hu
    have gm : gainC ≤ M := by dsimp only [M]; linarith only [Kp,ln]
    calc
      _ ≤ _ := bx
      _ = gainC*H := by dsimp only [gainC]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right gm hH.le
  · apply (div_le_iff₀ qpos).mp
    rw [W.leverage]
    have absRatio : |b 0 / E| ≤ 2*K := by
      rw [abs_div,abs_of_pos bp,abs_of_pos Epos,div_eq_mul_inv]
      have bnd : b 0 ≤ K := (le_abs_self _).trans (bu 0)
      nlinarith only [mul_le_mul bnd i2 (inv_nonneg.mpr Epos.le) Kp.le]
    have sqR : (b 0/E)^2 ≤ (2*K)^2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg (by positivity : 0≤2*K)] using absRatio)
    have lev := mul_le_mul hγ sqR (sq_nonneg _) hΓ.le
    have lm : levC ≤ M := by dsimp only [M]; linarith only [Kp,gn]
    exact mul_le_mul_of_nonneg_right (lev.trans lm) ωp.le
  · change |ρ - _| ≤ _
    rw [wl,←mul_sub,abs_mul,abs_of_pos ωp]
    have le := mul_le_mul_of_nonneg_left ea ωp.le
    calc
      _ ≤ ClusterCardinal.massScale x w z*(K*H) := le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Kl ωp.le) hH.le]




end ClusterAtomic
