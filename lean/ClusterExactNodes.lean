import ClusterCertificate

/-! The exact, purely highest-moment perturbation realizes the explicit comparison
kernel by a degree-r quadrature. All r zeros are simple, real and O(H). -/
open Finset Polynomial ClusterGram ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterExactNodes

def topOnly (r : ℕ) (j : Fin (2*r+1)) : ℝ := if j=Fin.last (2*r) then 1 else 0

theorem topOnlyCoeff (r : ℕ) (p : ℝ[X]) : perturb (topOnly r) p=p.coeff (2*r) := by
  simp [perturb,topOnly,ite_mul]

theorem highestGram {r} (hr : 0<r) (x w : Fin r→ℝ) (z β : ℝ) (hx : Function.Injective x)
    (hz : ∀i,z≠x i) (hw : ∀i,0<w i) :
    ClusterAtomic.G x w z (topOnly r) (gapScale x w z*β) =
      Matrix.diagonal (diagWeight (r:=r) β) := by
  have dR (i : Fin r) : (R x i).natDegree=r-1 := by
    change (Lagrange.nodal (univ.erase i) x).natDegree=_
    simp [Lagrange.natDegree_nodal,card_erase_of_mem]
  have dP : (P x).natDegree=r := by
    change (Lagrange.nodal univ x).natDegree=_
    simp [Lagrange.natDegree_nodal]
  have mP : (P x).Monic := Lagrange.nodal_monic
  obtain ⟨h1,h2,h3⟩ := normGramEntries hr x w (topOnly r) z (gapScale x w z*β) hx hz hw
  have prodl (i j : Fin r) : ((R x i)*(R x j)).coeff (2*r)=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_mul_le ..).trans_lt (by rw [dR,dR]; omega)
  have prodm (i : Fin r) : ((R x i)*(P x)).coeff (2*r)=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_mul_le ..).trans_lt (by rw [dR,dP]; omega)
  have prodt : ((P x)^2).coeff (2*r)=1 := by
    rw [←show ((P x)^2).natDegree=2*r by rw [mP.natDegree_pow,dP], coeff_natDegree]; exact mP.pow _
  have gs := harmonic_positive hr hx hz hw
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      change functional x w (topOnly r) _ (_ * _) = _
      rw [←sq]
      simpa [topOnlyCoeff,prodt,gs.ne',diagWeight] using h3
    | succ j =>
      change functional x w (topOnly r) _ (_ * _) = _
      rw [mul_comm (ClusterAtomic.axis x w z 0)]
      simpa [topOnlyCoeff,prodm] using h2 j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      change functional x w (topOnly r) _ (_ * _) = _
      simpa [topOnlyCoeff,prodm] using h2 i
    | succ j =>
      change functional x w (topOnly r) _ (_ * _) = _
      simpa [topOnlyCoeff,prodl,Matrix.diagonal_apply,diagWeight] using h1 i j

/-- Real locations and positive weights for the exact lower comparison kernel;
the query mass attains the profile with equality. -/
theorem exactNodes {r} (hr : 0<r) (x w : Fin r→ℝ) (z β H : ℝ) (hb : 0<β)
    (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i) (ws : ∑i,w i=1)
    (hxH : ∀i,|x i|≤H) (hzH : |z|≤H) :
    ∃ V : Finset ℝ, V.card=r ∧ ClusterCertificate.kernel x w z β=Lagrange.nodal V id ∧
    z∉V ∧ (∀s∈V, |s|≤(1+(r:ℝ)*(2*β))*H) ∧
    ∃ (y pw : Fin (r+1)→ℝ) (i : Fin (r+1)), Function.Injective y ∧ y i=z ∧
    (∀j,0<pw j) ∧ (∑j,pw j)=1 ∧ pw i=massScale x w z*profile β ∧
    (∀j,j≠i → y j∈V) ∧
    ∀j : Fin (2*r+1), ∑l,pw l*y l^j.val = (∑l,w l*x l^j.val) + gapScale x w z*β*topOnly r j := by
  classical
  let b := baseVector β (v x w z)
  let L := functional x w (topOnly r) (gapScale x w z*β)
  have hG := highestGram hr x w z β hx hz hw
  have ev := (evalBasis hr x w z hx hz hw).2.2.2
  have hep : dotProduct (ClusterAtomic.e x w z) b = β⁻¹+1 := by
    simp only [dotProduct,Fin.sum_univ_succ,ClusterAtomic.e,Fin.cons_zero,Fin.cons_succ,b,
      baseVector,Fin.cases_zero,Fin.cases_succ,one_mul,←sq,ev]
  have ed : 0<β⁻¹+1 := by positivity
  have bne : b 0≠0 := by simp [b,baseVector,hb.ne']
  have eqn : (ClusterAtomic.G x w z (topOnly r) (gapScale x w z*β)).mulVec b=ClusterAtomic.e x w z := by
    rw [hG]
    funext i
    rw [Matrix.mulVec_diagonal]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [b,baseVector,diagWeight,ClusterAtomic.e,hb.ne']
    · simp [b,baseVector,diagWeight,ClusterAtomic.e]
  have pd (h : Fin (r+1)→ℝ) (hne : h≠0) :
      0< dotProduct h ((ClusterAtomic.G x w z (topOnly r) (gapScale x w z*β)).mulVec h) := by
    rw [hG]
    unfold dotProduct
    simp only [Matrix.mulVec_diagonal]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have pp (j : Fin (r+1)) : 0<diagWeight β j := Fin.cases hb (fun _ => zero_lt_one) j
    apply sum_pos' (fun j _ => by change 0≤h j*(diagWeight β j*h j); nlinarith [mul_nonneg (pp j).le (sq_nonneg (h j))])
    refine ⟨i,mem_univ i,?_⟩
    change 0<h i*(diagWeight β i*h i)
    nlinarith only [mul_pos (pp i) (sq_pos_of_ne_zero hi)]
  obtain ⟨W⟩ := ClusterAtomic.fromNormalized hr x w z (topOnly r) (gapScale x w z*β)
    hx hz hw b bne eqn (hep.trans_ne ed.ne') pd
  have u0 : topOnly r 0=0 := by simp [topOnly, Fin.ext_iff]; omega
  obtain ⟨V,vc,hW,nz⟩ := ClusterAtomic.nodalFactorization hr x w z (topOnly r)
    (gapScale x w z*β) b W ws u0
  have cf (i) : W.coef i=β*v x w z i*scale x w z i := by
    rw [W.coef_eq]; simp [b,baseVector,div_eq_mul_inv,mul_comm]
  have EQ : ClusterCertificate.kernel x w z β = W.Q := by
    rw [W.expansion,ClusterCertificate.kernel,Finset.mul_sum]; congr 1
    apply sum_congr rfl
    intro i _
    rw [basisLower,←mul_assoc,←map_mul,←mul_assoc,←map_mul,cf]; congr 2
    dsimp [scale]; ring
  have cfbd (i) : |W.coef i| ≤ (2*β)*H := by
    have bd : (v x w z i)^2 ≤ ∑j,(v x w z j)^2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
    rw [ev] at bd
    have vp : |v x w z i|≤1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    rw [cf,abs_mul,abs_mul,abs_of_pos hb]
    have a := (scaleBound hr x w z H hx hz hw hxH hzH).2 i
    calc
      _ ≤ (β*1)*(2*H) := mul_le_mul (mul_le_mul_of_nonneg_left vp hb.le) a (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have std : L 1=1 := by simpa [L,ws,u0] using rawMoments x w (topOnly r) (gapScale x w z*β) (0 : Fin (2*r+1))
  obtain ⟨y,pw,i,inj,yi,pos,ms,pr,root,mom⟩ := ClusterRealNodes.anchoredRecovery hr
    W.monic W.degreeQ L std W.positive z W.factor W.reproduce
  refine ⟨V,vc,EQ.trans hW,nz,?_,y,pw,i,inj,yi,pos,ms,?_,?_,?_⟩
  · intro s hs
    apply physicalRootRadius x hr W.coef H (2*β) hxH cfbd s
    have hzero : W.Q.eval s=0 := hW ▸ Lagrange.eval_nodal_at_node (v:=id) hs
    simpa [W.expansion,eval_finset_sum] using hzero
  · rw [pr,W.weight,hep]; unfold profile; field_simp
  · intro j ji
    have q := root j ji
    rw [hW,Lagrange.eval_nodal,prod_eq_zero_iff] at q
    obtain ⟨s,hs,he⟩ := q
    simpa [sub_eq_zero.mp he] using hs
  · intro j
    have q := mom (X^j.val) (by rw [natDegree_X_pow]; omega)
    rw [show L _ = _ from rawMoments x w (topOnly r) (gapScale x w z*β) j] at q
    simpa only [eval_pow,eval_X,mul_comm (pw _) _] using q.symm

end ClusterExactNodes