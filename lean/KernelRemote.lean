import KernelReference
import ClusterRemoteTools
/-! Positive finite-site recovery for an arbitrary finite C^M dictionary on any
physical domain containing a neighborhood of the centre. Boundary generators are
represented by finite sites at the actual measurement precision. -/
open Finset Set MeasureTheory ClusterCardinal ClusterReadings ClusterRemoteTools
open scoped BigOperators
noncomputable section
namespace KernelRemote

def target {n m r} (f : Fin n→ℕ→ℝ→ℝ) (u : Fin (2*r+1)→ℝ) (c : Fin m→ℝ)
    (v : Fin m→Fin n→ℝ) (k : Fin n) := KernelLocal.jet (f k) u+∑j,c j*(v j k-f k 0 0)

theorem finiteRecovery (r n m : ℕ) (hr : 0<r) (lo hi radius : ℝ)
    (hlo : 0<lo) (hhi : lo≤hi) (rp : 0<radius) (phys : Set ℝ) (inside : ∀s,|s|≤radius → s∈phys)
    (f : Fin n→ℕ→ℝ→ℝ) (S Z : ℝ) (sp : 0<S) (zp : 0≤Z)
    (df : ∀k,KernelMoving.chain (2*r) (f k) S) (fb : ∀k y,y∈Icc (-S) S → |f k (2*r) y|≤Z) (u : Fin (2*r+1)→ℝ)
    (u0 : u 0=0) (ut : u (Fin.last (2*r))=1) (c : Fin m→ℝ) (cn : ∀j,0≤c j)
    (v : Fin m→Fin n→ℝ) (remote : ∀H : ℝ, 0<H → ∃y : Fin m→ℝ, (∀j,y j∈phys) ∧
      ∀j k,|f k 0 (y j)-v j k|≤H) :
    ∃ R K h : ℝ,1≤R ∧ 0<K ∧ 0<h ∧ ∀(x w : Fin r→ℝ)(z H β : ℝ), Function.Injective x →
    (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → (∀i,|x i|≤H) → |z|≤H →
    0<H → H≤h → lo≤β → β≤hi →
    ∃ (μ : Measure ℝ) (sites : Fin (r+1)⊕Fin m→ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ y ∂μ,y∈Set.range sites) ∧ (∀j,sites j∈phys) ∧
      Function.Injective (fun j=>sites (Sum.inl j)) ∧ (∃j,sites (Sum.inl j)=z) ∧
      (∀j,|sites (Sum.inl j)|≤R*H) ∧ massScale x w z*profile β≤μ.real {z} ∧
      ∀ω : ℝ,(∀k s,|s|≤R*H → |f k (2*r) s-f k (2*r) 0|≤ω) →
      ∀k,|(∫y,f k 0 y ∂μ)-lawEval w x (f k 0)-
        gapScale x w z*β*target f u c v k|≤K*(gapScale x w z*(H+ω)) := by
  classical
  have hip := hlo.trans_le hhi
  obtain ⟨R,M,h,R1,Mp,hp,loc⟩ := KernelLocal.prescribedReadings r n hr lo (2*hi) hlo
    (by linarith) f S Z sp zp df fb u u0 ut
  obtain ⟨B,hb,Bp,hbp,refbd⟩ := KernelReference.near hr f S sp df
  let J := ∑k,|KernelLocal.jet (f k) u|
  let S := ∑j,c j
  let T := 2*hi*S
  have Jn : 0≤J := sum_nonneg (fun _ _ => abs_nonneg _)
  have Sn : 0≤S := sum_nonneg (fun j _ => cn j)
  have Tn : 0≤T := by dsimp [T]; positivity
  let K := 1+M+2*hi^2*T*J+hi*S*(1+B)
  have kp : 0<K := by dsimp [K]; positivity
  let L := 1+(1+hi)*T
  have Lp : 0<L := by dsimp [L]; positivity
  have Rp := zero_lt_one.trans_le R1
  have lh : 0<radius/R := div_pos rp Rp
  refine ⟨R,K,min (min h hb) (min (radius/R) (min (1/2) (1/(2*L)))),R1,kp,
    lt_min (lt_min hp hbp) (lt_min lh (lt_min (by norm_num) (one_div_pos.mpr (by positivity)))),?_⟩
  intro x w z H β hx hz hw ws rx rz Hp Hs lb ub
  have hloc := Hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have href := Hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hphy := (le_div_iff₀ Rp).mp (Hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 : 2*H≤1 := by linarith only [Hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have hL := (le_div_iff₀ (show 0<2*L by positivity)).mp
    (Hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let D := gapScale x w z
  let δ := D*β
  let τ := δ*S
  have Dp : 0<D := harmonic_positive hr hx hz hw
  have bp := hlo.trans_le lb
  have dp : 0<δ := mul_pos Dp bp
  have tn : 0≤τ := mul_nonneg dp.le Sn
  have ts : τ≤T*H := by
    have dH := smallGap hr x w z H hx hz hw ws rx rz h2
    change D≤2*H at dH
    dsimp only [τ,δ,T]
    calc
      _ ≤ (2*H)*hi*S := mul_le_mul_of_nonneg_right (mul_le_mul dH ub bp.le (by positivity)) Sn
      _ = _ := by ring
  have tiny : (1+β)*τ≤1/2 := by
    have t := mul_le_mul (show 1+β≤1+hi by linarith) ts tn (by linarith)
    have b : ((1+hi)*T)*H ≤ L*H := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) Hp.le
    nlinarith only [t,b,hL]
  let η := β/(1-(1+β)*τ)
  obtain ⟨bl,bu,τp,exactMass,changed⟩ := compensatedOdds β τ bp tn tiny
  obtain ⟨y,p,i,yinj,yi,pp,ps,yr,anch,obs⟩ := loc x w z H η hx hz hw ws Hp hloc rz rx
    (lb.trans bl) (bu.trans (by linarith only [ub]))
  obtain ⟨remoteY,remoteL,rRead⟩ := remote H Hp
  let site : Fin (r+1) ⊕ Fin m → ℝ := Sum.elim y remoteY
  let wt : Fin (r+1) ⊕ Fin m → ℝ := Sum.elim (fun j=>(1-τ)*p j) (fun j=>δ*c j)
  have wtn (j) : 0≤wt j := by
    cases j with
    | inl j => exact mul_nonneg τp (pp j).le
    | inr j => exact mul_nonneg dp.le (cn j)
  have wts : ∑j,wt j=1 := by
    rw [Fintype.sum_sum_type]
    change (∑j,(1-τ)*p j)+(∑j,δ*c j)=1
    rw [←mul_sum,←mul_sum,ps,mul_one]; dsimp [τ,S]; ring
  have phy (j) : site j∈phys := by
    cases j with
    | inl j => exact inside _ ((yr j).trans (by linarith only [hphy]))
    | inr j => exact remoteL j
  let l:= -(∑j,|site j|)
  have lower (j) : l≤site j := by
    have p:=single_le_sum (s:=univ) (fun j _=>abs_nonneg (site j)) (mem_univ j)
    dsimp only [l]; linarith only [p,neg_abs_le (site j)]
  obtain ⟨μ,prob,supp,_,mass,read⟩ := finiteLaw site wt (Sum.inl i) wtn wts l lower
  refine ⟨μ,site,prob,supp,phy,yinj,⟨i,yi⟩,yr,?_,?_⟩
  · change (1-τ)*p i≤μ.real {y i} at mass
    rw [yi] at mass
    apply le_trans _ mass
    have eq : massScale x w z*profile β=(1-τ)*(massScale x w z*profile η) := by
      rw [←exactMass]; dsimp [η]; ring
    rw [eq]; exact mul_le_mul_of_nonneg_left anch τp
  · intro ω modg k
    have ωn : 0≤ω := (abs_nonneg _).trans (modg k 0 (by simpa using (mul_pos Rp Hp).le))
    let funK := f k 0
    let Jk := KernelLocal.jet (f k) u
    let U := lawEval p y funK
    let V := lawEval w x funK
    let N := ∑j,c j*(funK (remoteY j)-v j k)
    have Jbd : |Jk|≤J := single_le_sum (fun j _ => abs_nonneg (KernelLocal.jet (f j) u)) (mem_univ k)
    have nb : |N| ≤ S*H := by
      apply (abs_sum_le_sum_abs _ _).trans
      rw [show S*H=∑j,c j*H by dsimp [S]; rw [sum_mul]]
      exact sum_le_sum (fun j _ => by rw [abs_mul,abs_of_nonneg (cn j)]; exact mul_le_mul_of_nonneg_left (rRead j k) (cn j))
    have r0 := refbd H Hp.le href x w (fun j=>(hw j).le) ws rx k
    change |V-f k 0 0|≤B*H at r0
    have e1 := obs ω modg k
    change |U-V-D*η*Jk|≤M*(D*(H+ω)) at e1
    have rd : (∫y,funK y ∂μ) = (1-τ)*U+δ*(∑j,c j*funK (remoteY j)) := by
      rw [read,Fintype.sum_sum_type]
      dsimp [site,wt,lawEval,U]
      simp only [mul_assoc,mul_sum]
    have net : (∫y,funK y ∂μ)-V-δ*target f u c v k =
        (1-τ)*(U-V-D*η*Jk) + D*((1-τ)*η-β)*Jk + δ*N + τ*(f k 0 0-V) := by
      rw [rd]
      dsimp only [target,N,Jk]
      simp only [mul_sub,sum_sub_distrib,←sum_mul]

      dsimp only [τ,δ,S]; ring
    have f1 : |(1-τ)*(U-V-D*η*Jk)| ≤ M*(D*(H+ω)) := by
      rw [abs_mul,abs_of_nonneg τp]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [tn])).trans e1
    have hs2 : |(1-τ)*η-β| ≤ 2*hi^2*(T*H) := by
      apply changed.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [bp,hip]) ub) (by norm_num)) ts tn (by positivity)
    have f2 : |D*((1-τ)*η-β)*Jk|≤(2*hi^2*T*J)*(D*H) := by
      rw [abs_mul,abs_mul,abs_of_pos Dp]
      calc
        _ ≤ (D*(2*hi^2*(T*H)))*J := mul_le_mul (mul_le_mul_of_nonneg_left hs2 Dp.le) Jbd (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have f3 : |δ*N|≤(hi*S)*(D*H) := by
      rw [abs_mul,abs_of_pos dp]
      calc
        _ ≤ δ*(S*H) := mul_le_mul_of_nonneg_left nb dp.le
        _ ≤ _ := by dsimp only [δ]; nlinarith only [mul_le_mul_of_nonneg_right ub (show 0≤D*S*H by positivity)]
    have f4 : |τ*(f k 0 0-V)|≤(hi*S*B)*(D*H) := by
      rw [abs_mul,abs_of_nonneg tn,abs_sub_comm]
      calc
        _ ≤ τ*(B*H) := mul_le_mul_of_nonneg_left r0 tn
        _ ≤ _ := by dsimp only [τ,δ]; nlinarith only [mul_le_mul_of_nonneg_right ub (show 0≤D*S*B*H by positivity)]
    change |(∫y,funK y ∂μ)-V-δ*target f u c v k|≤K*(D*(H+ω))
    rw [net]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) f4).trans
    apply (add_le_add (add_le_add (abs_add_le _ _) f3) le_rfl).trans
    apply (add_le_add (add_le_add (add_le_add f1 f2) le_rfl) le_rfl).trans
    have extras : 0≤2*hi^2*T*J+hi*S*(1+B) := by positivity
    dsimp only [K]; nlinarith only [mul_nonneg Dp.le Hp.le,mul_nonneg Dp.le ωn,
      mul_nonneg extras (mul_nonneg Dp.le ωn)]

end KernelRemote