import StieltjesPerturbRaw

open Set Finset Polynomial Matrix Filter Topology
open scoped BigOperators
namespace StieltjesPerturbSupport
open StieltjesPerturb StieltjesPerturbPole StieltjesPerturbPoly ClusterGram
noncomputable section

def distance {r} (t : ℝ) (x e : Fin r → ℝ) := q (fun i=> x i - F t*e i)

theorem point_strong {r} (t : ℝ) (ht : 0<t) (x e b : Fin r → ℝ) (he : q e=1) :
    F t+2*(F t)^2*ip e b-2*(F t)^2*q b+distance t x e/2 ≤ q x+t*(1-ip e x+ip b x)^2 := by
  have ds : distance t x e/2 ≤ q (fun i=>x i-F t*(e i-b i))+(F t)^2*q b := by
    unfold distance q; rw [sum_div,mul_sum,←sum_add_distrib]
    apply sum_le_sum; intro i _
    nlinarith only [sq_nonneg (x i-F t*e i+2*F t*b i)]
  rw [sq_shift,he] at ds
  have hh := mul_nonneg ht.le (sq_nonneg ((1-ip e x+ip b x)-F t/t))
  have ha : 2*F t-(F t)^2*(1+(1/t))=F t := by unfold F; field_simp; ring
  have rat : t*(1-ip e x+ip b x-F t/t)^2=t*(1-ip e x+ip b x)^2-2*F t*(1-ip e x+ip b x)+(F t)^2/t := by field_simp; ring
  rw [rat] at hh; simp only [div_eq_mul_inv,one_mul] at hh ha
  linarith only [ds,hh,ha]

theorem stable {r m} (t : ℝ) (ht : 0<t) (u : Fin m → ℝ) (hu : ∀ j,0≤u j) (hs : ∑ j,u j=1)
    (e x : Fin r → ℝ) (he : q e=1) (b : Fin m → Fin r → ℝ) (hx : J t u e b x=extremum t u e b) :
    distance t x e ≤ 2*(F t)^2*(2+t)*width u b := by
  have lo : F t+2*(F t)^2*signedTerm u e b-2*(F t)^2*width u b+distance t x e/2 ≤ J t u e b x := by
    have split : J t u e b x = ∑ j,u j*(q x+t*(1-ip e x+ip (b j) x)^2) := by
      unfold J; simp only [mul_add,sum_add_distrib,←sum_mul,hs,one_mul]
      rw [mul_sum]; congr 1; apply sum_congr rfl; intro _ _; ring
    rw [split]
    calc _ = ∑ j,u j*(F t+2*(F t)^2*ip e (b j)-2*(F t)^2*q (b j)+distance t x e/2) := by
           simp only [signedTerm,width,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,hs,one_mul]
           simp only [mul_sum, mul_left_comm, mul_comm, mul_assoc]
         _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (point_strong t ht x e (b j) he) (hu j)
  rw [hx] at lo
  linarith only [lo,(signed_sandwich ht u hu hs e he b).2]

theorem last_close {r} (t : ℝ) (e x : Fin r → ℝ) (he : q e=1) :
    ((1-ip e x)-(1-F t))^2 ≤ distance t x e := by
  have cs:=dot_sq e (fun i=>x i-F t*e i)
  rw [he,one_mul] at cs
  have eq : ip e (fun i=>x i-F t*e i)=ip e x-F t := by
    unfold ip; simp only [mul_sub, sum_sub_distrib]
    congr 1
    calc _ = (F t)*q e := by unfold q; rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
         _ = _ := by rw [he,mul_one]
  rw [eq] at cs
  dsimp only [distance]
  nlinarith only [cs]

theorem risk_zero {r m} (t : ℝ) (u : Fin m → ℝ) (hs : ∑ j,u j=1)
    (e : Fin r → ℝ) (b : Fin m → Fin r → ℝ) : J t u e b 0=t := by
  simp [J,q,ip,hs]

theorem size_opt {r m} (t : ℝ) (ht : 0<t) (u : Fin m → ℝ) (hu : ∀ j,0≤u j) (hs : ∑ j,u j=1)
    (e x : Fin r → ℝ) (b : Fin m → Fin r → ℝ) (hx : J t u e b x=extremum t u e b) :
    ∀ i, |x i|≤Real.sqrt t := by
  have lb (c : Fin r → ℝ) : q c≤J t u e b c := le_add_of_nonneg_right (mul_nonneg ht.le
    (sum_nonneg (fun j _ => mul_nonneg (hu j) (sq_nonneg _))))
  have h := csInf_le (s:=Set.range (J t u e b)) ⟨0,fun _ ⟨v,h⟩=>h ▸ (nonneg_q v).trans (lb v)⟩
    (mem_range_self (0:Fin r → ℝ))
  rw [risk_zero _ _ hs] at h
  have hh : q x≤t := (lb x).trans (hx ▸ h)
  intro i
  exact Real.le_sqrt_of_sq_le (by simpa using (single_le_sum (s:=univ) (fun j _=>sq_nonneg (x j)) (mem_univ i)).trans hh)

/-- Multiplying the section polynomial by d/s makes its leading term P. -/
theorem cleared {r} (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ) (y : ℝ)
    (hd : signedD x w z≠0) (hs : 1-ip (v x w z) c≠0) :
    (signedD x w z/(1-ip (v x w z) c))*(fam x w z c).eval y =
      (P x).eval y+∑ i,(c i*scale x w z i/(1-ip (v x w z) c))*(R x i).eval y := by
  simp only [fam,eval_add,eval_mul,eval_finset_sum,eval_C,basisLast,basisLower,mul_add,mul_sum]
  congr 1
  · field_simp [hd,hs]; ring
  · apply sum_congr rfl; intro i _; unfold scale; ring

theorem good_nodes {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η L eps : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hp : ∀ j,p j≤0) (hδ : ∀ i,|scale x w z i|≤eps) (hη : 0<η)
    (c : Fin r → ℝ)
    (hc : J (t p a x w z η) (weights p a x) (v x w z) (channels p x w z) c =
      extremum (t p a x w z η) (weights p a x) (v x w z) (channels p x w z))
    (small : 2*(F (t p a x w z η))^2*(2+t p a x w z η)*(r*(eps/L)^2) < ((1-F (t p a x w z η))/2)^2)
    (small' : r*eps*Real.sqrt (t p a x w z η) < L*((1-F (t p a x w z η))/2)) :
    (1-F (t p a x w z η))/2 < 1-ip (v x w z) c ∧
    ∀ y : ℝ,(fam x w z c).eval y=0 → 0<y := by
  let T:=t p a x w z η
  let f:=F T
  let s:=1-ip (v x w z) c
  have sep (j : Fin m) (i : Fin r) : p j≠x i := by linarith [hp j,hxl i]
  have hC := cpos p a x ha hact sep
  obtain ⟨hpos,hs⟩ := prob p a x ha hC
  obtain ⟨hroot,_,_,he⟩ := evalBasis hr x w z hx hz hw
  have hd : signedD x w z≠0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) hroot.ne'
  have ht : 0<T := div_pos (mul_pos hη hC) (sq_pos_of_ne_zero hd)
  have hf : 0<(1-f)/2 := by
    dsimp only [f,F]; rw [div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)]; apply sub_pos.mpr
    apply (div_lt_iff₀ (by linarith : 0<1+T)).2; linarith
  have hwidth := width_le p a x w z L eps hL hxl hp hδ hpos hs
  have dBound := stable T ht _ hpos hs _ c he _ hc
  have dl := last_close T (v x w z) c he
  have cert : (s-(1-f))^2 < ((1-f)/2)^2 := dl.trans_lt (dBound.trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwidth (by positivity)) small))
  have hs' : (1-f)/2<s := by nlinarith only [cert,sq_nonneg (s-((1-f)/2)),hf]
  have sn := hf.trans hs'
  refine ⟨hs',?_⟩
  intro y hy
  have scaled := cleared x w z c y hd sn.ne'
  rw [hy,mul_zero] at scaled
  obtain ⟨i,hi⟩ := perturbationRootLocation x hr _ y scaled.symm
  have hcsize := size_opt T ht _ hpos hs (v x w z) c _ hc
  have summ : (∑ j, |c j*scale x w z j/s|) ≤ r*(Real.sqrt T*eps/s) := by
    calc _≤ ∑ _ : Fin r, Real.sqrt T*eps/s := by
              apply sum_le_sum; intro j _
              rw [abs_div,abs_mul,abs_of_pos sn]
              exact div_le_div_of_nonneg_right
                (mul_le_mul (hcsize j) (hδ j) (abs_nonneg _) (Real.sqrt_nonneg _)) sn.le
         _=_ := by simp
  change |y-x i| ≤ ∑ j, |c j*scale x w z j/s| at hi
  have rg : (r:ℝ)*(Real.sqrt T*eps/s)<L := by
    rw [←mul_div_assoc,div_lt_iff₀ sn]
    change (r:ℝ)*eps*Real.sqrt T<L*((1-f)/2) at small'
    calc _=(r:ℝ)*eps*Real.sqrt T := by ring
         _ < _ := small'.trans (mul_lt_mul_of_pos_left hs' hL)
  have inside := (abs_lt.mp ((hi.trans summ).trans_lt rg)).1
  linarith [hxl i]
theorem exact_degree {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ) (c : Fin r → ℝ)
    (hd : signedD x w z≠0) (hs : 1-ip (v x w z) c≠0) : (fam x w z c).natDegree=r := by
  have dtop : (C (1-ip (v x w z) c)*basisLast x w z).natDegree = r := by
    rw [natDegree_C_mul hs,basisLast,natDegree_C_mul (inv_ne_zero hd)]
    simp [P,factors]
  have dbot : (∑ i,C (c i)*basisLower x w i).natDegree ≤ r-1 := by
    apply natDegree_sum_le_of_forall_le; intro i _
    apply (natDegree_C_mul_le _ _).trans
    unfold basisLower; apply (natDegree_C_mul_le _ _).trans
    simp [R,factors]
  have dl : (∑ i,C (c i)*basisLower x w i).natDegree < (C (1-ip (v x w z) c)*basisLast x w z).natDegree := by rw [dtop]; omega
  rw [fam,natDegree_add_eq_left_of_natDegree_lt dl,dtop]

theorem reproducer_support {r m} (hr : 0<r) (p a : Fin m → ℝ) (x w : Fin r → ℝ) (z η L eps : ℝ)
    (hx : Function.Injective x) (hz : ∀ i,z≠x i) (hw : ∀ i,0<w i)
    (ha : ∀ j,0≤a j) (hact : ∃ j,0<a j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hp : ∀ j,p j≤0) (hδ : ∀ i,|scale x w z i|≤eps) (hη : 0<η)
    (small : 2*(F (t p a x w z η))^2*(2+t p a x w z η)*(r*(eps/L)^2) < ((1-F (t p a x w z η))/2)^2)
    (small' : r*eps*Real.sqrt (t p a x w z η) < L*((1-F (t p a x w z η))/2)) :
    let B:= (StieltjesPerturbMatrix.G p a x w η)⁻¹ *ᵥ StieltjesGram.vec r z
    (StieltjesGram.poly B).natDegree=r ∧ ∀ y : ℝ,(StieltjesGram.poly B).eval y=0 → 0<y := by
  let M:=StieltjesPerturbMatrix.G p a x w η
  let B:=M⁻¹ *ᵥ StieltjesGram.vec r z
  let k:=StieltjesPerturbMatrix.K p a x w z η
  let g:=Real.sqrt (ClusterCardinal.massScale x w z)
  let s:=(g*k)⁻¹
  let Q:=StieltjesGram.poly (s • B)
  let c:= fun i=>Q.eval (x i)*Real.sqrt (w i)
  have sep (j : Fin m) (i : Fin r) : p j≠x i := by linarith [hp j,hxl i]
  have hC := cpos p a x ha hact sep
  have hg : 0<g := (evalBasis hr x w z hx hz hw).1
  have pos := StieltjesPerturbMatrix.strict_pos p a x w η hx hw ha hact sep hη
  obtain ⟨hk,hm⟩:=StieltjesPerturbMatrix.inverse_min p a x w z η pos hg
  have hk' : 0<k:=hk
  have hs : s≠0 := inv_ne_zero (mul_ne_zero hg.ne' hk'.ne')
  have hd : signedD x w z≠0 := mul_ne_zero (ClusterCardinal.annihilator_ne_zero hz) hg.ne'
  have Mb : M *ᵥ B=StieltjesGram.vec r z := by
    dsimp [B]; rw [Matrix.mulVec_mulVec,M.mul_nonsing_inv (StieltjesPerturbMatrix.determinant _ _ _ _ _ pos),Matrix.one_mulVec]
  have bk : B ⬝ᵥ StieltjesGram.vec r z=k := dotProduct_comm _ _
  have eQ : g*Q.eval z=1 := by
    unfold Q; rw [StieltjesGram.eval_poly,smul_dotProduct,smul_eq_mul,bk]
    dsimp only [s]; field_simp [hg.ne',hk'.ne']
  have rep : Q=fam x w z c:=covers hr x w z hx hz hw Q (StieltjesGram.deg_poly _) eQ
  have val : risk p a x w η Q=(ClusterCardinal.massScale x w z*k)⁻¹ := by
    unfold Q; rw [←StieltjesPerturbMatrix.diag]
    change (s • B) ⬝ᵥ (M *ᵥ (s • B))=_
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,Mb,bk]
    have g2 : g^2=ClusterCardinal.massScale x w z := Real.sq_sqrt (Real.sqrt_pos.mp hg).le
    rw [←g2]; dsimp only [s]; field_simp [hg.ne',hk'.ne']; ring
  have cost := risk_eq hr p a x w z η hx hz hw sep hC.ne' c
  rw [←rep,val] at cost
  have hc := cost.symm.trans hm.csInf_eq.symm
  rw [poly_set hr p a x w z η hx hz hw sep hC.ne'] at hc
  obtain ⟨h1,h2⟩:=good_nodes hr p a x w z η L eps hx hz hw ha hact hL hxl hp hδ hη c hc small small'
  have ht : 0<t p a x w z η := div_pos (mul_pos hη hC) (sq_pos_of_ne_zero hd)
  have hf : 0<(1-F (t p a x w z η))/2 := by
    apply div_pos _ (by norm_num); apply sub_pos.mpr; unfold F; apply (div_lt_iff₀ (by linarith)).2; linarith
  have coeff : Q=C s*(StieltjesGram.poly B) := by
    unfold Q StieltjesGram.poly; rw [mul_sum]; apply sum_congr rfl; intro i _
    simp [mul_assoc]
  have dq := exact_degree hr x w z c hd (hf.trans h1).ne'
  rw [←rep,coeff,natDegree_C_mul hs] at dq
  refine ⟨dq,?_⟩
  intro y hy; apply h2
  rw [←rep,coeff,eval_mul,eval_C,hy,mul_zero]

/-- Both physical support tests hold on one neighbourhood for a whole bounded interval of ξ. -/
theorem uniform_threshold (r : ℕ) {L U : ℝ} (hL : 0<L) (hU : 0<U) :
    ∀ᶠ eps : ℝ in 𝓝 0, 0≤eps → ∀ T : ℝ,0<T → T≤U →
      2*(F T)^2*(2+T)*(r*(eps/L)^2) < ((1-F T)/2)^2 ∧
      r*eps*Real.sqrt T < L*((1-F T)/2) := by
  let H:=1/(2*(1+U))
  have hH : 0<H := by unfold H; positivity
  have small₁ : ContinuousAt (fun s : ℝ=> 2*(2+U)*((r:ℝ)*(s/L)^2)) 0 := by fun_prop
  have small₂ : ContinuousAt (fun s : ℝ=> (r:ℝ)*s*Real.sqrt U) 0 := by fun_prop
  filter_upwards [small₁.tendsto.eventually_lt_const (by simpa using sq_pos_of_pos hH : 2*(2+U)*((r:ℝ)*(0/L)^2)<H^2),
    small₂.tendsto.eventually_lt_const (by simpa using mul_pos hL hH : (r:ℝ)*0*Real.sqrt U<L*H)] with eps he₁ he₂
  intro hε T hT hTU
  have hF : 0≤F T := by unfold F; positivity
  have hF' : F T ≤ 1 := by unfold F; apply (div_le_iff₀ (by linarith)).2; linarith
  have hden : H ≤ (1-F T)/2 := by
    dsimp [H,F]
    rw [show (1-T/(1+T))/2=1/(2*(1+T)) by field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have fsq := pow_le_pow_left₀ hF hF' 2
  rw [one_pow] at fsq
  constructor
  · calc _ ≤ 2*(2+U)*((r:ℝ)*(eps/L)^2) := by gcongr; linarith
         _ < H^2 := he₁
         _ ≤ _ := pow_le_pow_left₀ hH.le hden 2
  · calc _ ≤ (r:ℝ)*eps*Real.sqrt U := by gcongr
         _ < L*H := he₂
         _ ≤ _ := mul_le_mul_of_nonneg_left hden hL.le

end
end StieltjesPerturbSupport