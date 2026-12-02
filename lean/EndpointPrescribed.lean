import EndpointAnchored
import EndpointFace

open scoped BigOperators Topology
open Set Filter EndpointAnchored EndpointFace EndpointOrientation ExponentialConfluence EndpointContacts
noncomputable section
namespace EndpointPrescribed

def jet {n : ℕ} (t w : Fin n→ℝ) (z : ℝ) (j : ℕ) :=
  ∑ i,w i*(t i)^j*Real.exp (t i*z)

def localFactor {n : ℕ} (t w : Fin n→ℝ) (z : ℝ) (j : ℕ) (x : ℝ) :=
  ∑ i,(w i*Real.exp (t i*z))*lift (t i) j (x-z)

theorem local_cont {n} (t w : Fin n→ℝ) (z : ℝ) (j : ℕ) : Continuous (localFactor t w z j) := by
  apply continuous_finset_sum
  intro i _; exact continuous_const.mul ((continuous_lift _ _).comp (continuous_id.sub continuous_const))

theorem local_at {n} (t w : Fin n→ℝ) (z : ℝ) (j : ℕ) :
    localFactor t w z j z=jet t w z j/(j.factorial:ℝ) := by
  unfold localFactor jet; simp_rw [sub_self,lift_zero,a,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;ring

theorem local_eq {n} (t w : Fin n→ℝ) (z : ℝ) (m : ℕ) (hz : ∀j<m,jet t w z j=0)
    (x : ℝ) : score t w x=(x-z)^m*localFactor t w z m x := by
  by_cases e : x=z
  · subst x; rw [local_at]; rcases m with _|m
    · simp [jet,score]
    · have h := hz 0 (by omega);simpa [jet,score] using h
  have E (i : Fin n) : Real.exp (t i*x)=Real.exp (t i*z)*Real.exp (t i*(x-z)) := by
    rw [←Real.exp_add]; congr 1;ring
  have hp : ∑ i,w i*Real.exp (t i*z)*poly (t i) m (x-z)=0 := by
    unfold poly; simp_rw [Finset.mul_sum,←mul_assoc];rw [Finset.sum_comm]
    apply Finset.sum_eq_zero;intro j hj;rw [←Finset.sum_mul,←sub_self (0:ℝ)]
    have H := hz j (Finset.mem_range.mp hj)
    have H' : ∑ i,w i*Real.exp (t i*z)*a (t i) j=0 := by
      convert congrArg (fun u : ℝ => (j.factorial:ℝ)⁻¹*u) H using 1
      · dsimp;unfold jet;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;unfold a;ring
      · simp
    rw [H']; ring
  unfold score localFactor
  simp_rw [E,exact_lift m (sub_ne_zero.mpr e),←mul_assoc,mul_add,Finset.sum_add_distrib,hp,zero_add]
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring

def factors (S : Finset ℝ) (r : ℝ→ℕ) (x : ℝ) := ∏y∈S,(x-y)^(r y)

theorem factors_cont (S : Finset ℝ) (r : ℝ→ℕ) : Continuous (factors S r) := by
  unfold factors;fun_prop

theorem factors_ne {S : Finset ℝ} {x : ℝ} (h : x∉S) (r : ℝ→ℕ) : factors S r x≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun y hy => pow_ne_zero _ (sub_ne_zero.mpr (fun e => h (e ▸ hy))))

theorem factors_split {S : Finset ℝ} {z : ℝ} (hz : z∈S) (r : ℝ→ℕ) (x : ℝ) :
    (x-z)^(r z)*factors (S.erase z) r x=factors S r x := by
  unfold factors; exact Finset.mul_prod_erase S (fun y => (x-y)^r y) hz

def smooth {n} (t w : Fin n→ℝ) (S : Finset ℝ) (r : ℝ→ℕ) (x : ℝ) :=
  if x∈S then localFactor t w x (r x) x/factors (S.erase x) r x else score t w x/factors S r x

theorem avoid {S : Finset ℝ} {z : ℝ} (hz : z∉S) : ∀ᶠ x in 𝓝 z,x∉S :=
  S.finite_toSet.isClosed.isOpen_compl.eventually_mem hz

theorem smooth_cont {n} (t w : Fin n→ℝ) (S : Finset ℝ) (r : ℝ→ℕ)
    (hz : ∀z∈S,∀j<r z,jet t w z j=0) : Continuous (smooth t w S r) := by
  classical
  apply continuous_iff_continuousAt.mpr;intro z
  by_cases h : z∈S
  · have H := ((local_cont t w z (r z)).continuousAt (x:=z)).div
      (factors_cont (S.erase z) r).continuousAt (factors_ne (Finset.not_mem_erase z S) r)
    apply H.congr_of_eventuallyEq
    filter_upwards [avoid (Finset.not_mem_erase z S)] with x hx
    by_cases e : x=z
    · subst x; simp [smooth,h]
    · have hn : x∉S := fun hh => hx (Finset.mem_erase.mpr ⟨e,hh⟩)
      rw [smooth,if_neg hn,local_eq t w z _ (hz z h),←factors_split h]
      exact (mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr e)))
  · have H := ((deriv_score t w z).continuousAt).div (factors_cont S r).continuousAt (factors_ne h r)
    apply H.congr_of_eventuallyEq
    filter_upwards [avoid h] with x hx
    simp [smooth,hx]

theorem saturated {n} {t : Fin n→ℝ} (ht : StrictMono t) (w : Fin n→ℝ) (hw : ∃i,w i≠0)
    (S : Finset ℝ) (r : ℝ→ℕ) (cnt : (∑y∈S,r y)+1=n)
    (hz : ∀z∈S,∀j<r z,jet t w z j=0) :
    (∀z∈S,jet t w z (r z)≠0) ∧ ∀x∉S,score t w x≠0 := by
  classical
  constructor
  · intro z h e
    let ord (y : ℝ) := if y=z then r y+1 else r y
    have H := total_jet_count ht w hw S ord (by
      intro y hy j hj;by_cases he : y=z
      · subst y; simp [ord] at hj; rcases (Nat.le_of_lt_succ hj).lt_or_eq with h'|rfl
        · exact hz z h _ h'
        · exact e
      · exact hz y hy _ (by simpa [ord,he] using hj))
    rw [count_conditions] at H
    have he : ∑y∈S,ord y=(∑y∈S,r y)+1 := by
      calc
        _ = ∑y∈S,(r y+if y=z then 1 else 0) := Finset.sum_congr rfl (fun y _ => by by_cases hy : y=z <;> simp [ord,hy])
        _ = _ := by simp [Finset.sum_add_distrib,h]
    omega
  · intro x hx e
    let ord (y : ℝ) := if y=x then 1 else r y
    have H := total_jet_count ht w hw (insert x S) ord (by
      intro y hy j hj;rcases Finset.mem_insert.mp hy with rfl|hy
      · have hj' : j<1 := by simpa [ord] using hj
        have h0 : j=0 := by omega
        simpa [h0,score] using e
      · exact hz y hy _ (by simpa [ord,show y≠x from fun he => hx (he ▸ hy)] using hj))
    rw [count_conditions,Finset.sum_insert hx] at H
    have H' : ∑y∈S,ord y=∑y∈S,r y := Finset.sum_congr rfl (fun y hy => by
      simp [ord,show y≠x from fun he => hx (he ▸ hy)])
    simp [H',ord] at H;omega

theorem nonzero_smooth {n} {t : Fin n→ℝ} (ht : StrictMono t) (w : Fin n→ℝ) (hw : ∃i,w i≠0)
    (S : Finset ℝ) (r : ℝ→ℕ) (cnt : (∑y∈S,r y)+1=n)
    (hz : ∀z∈S,∀j<r z,jet t w z j=0) (x : ℝ) : smooth t w S r x≠0 := by
  classical
  obtain ⟨a,b⟩ := saturated ht w hw S r cnt hz
  by_cases h : x∈S
  · rw [smooth,if_pos h,local_at]; exact div_ne_zero (div_ne_zero (a x h) (by positivity)) (factors_ne (Finset.not_mem_erase x S) r)
  · rw [smooth,if_neg h];exact div_ne_zero (b x h) (factors_ne h r)


theorem unit_score {n} {t : Fin n→ℝ} (ht : StrictMono t) (S : Finset ℝ) (r : ℝ→ℕ)
    (cnt : (∑y∈S,r y)+1=n) {z : ℝ} (hz : z∈S) :
    ∃ w : Fin n→ℝ,(∀x∈S,∀j<r x,jet t w x j=0) ∧ jet t w z (r z)=(r z).factorial := by
  classical
  let ord (x : ℝ) := if x=z then r x+1 else r x
  have C : (jetConditions S ord).card=n := by
    rw [count_conditions,←cnt]
    calc
      _=∑x∈S,(r x+if x=z then 1 else 0) := Finset.sum_congr rfl (fun x _ => by by_cases e:x=z <;> simp [ord,e])
      _=_ := by simp [Finset.sum_add_distrib,hz]
  clear cnt; subst n
  let val := fun x j => if x=z ∧ j=r z then ((r z).factorial:ℝ) else 0
  obtain ⟨w,hw⟩ := prescribed_jet_interpolation ht S ord (le_refl _) val
  refine ⟨w,?_,?_⟩
  · intro x hx j hj
    have h : j<ord x := by by_cases e : x=z <;> simp [ord,e] at * <;> omega
    have h' : ¬(x=z ∧ j=r z) := by rintro ⟨rfl,rfl⟩;omega
    simpa [jet,val,h'] using hw x hx j h
  · simpa [jet,val] using hw z hz (r z) (by simp [ord])

theorem nowhere_sign (g : ℝ→ℝ) (hc : Continuous g) (hn : ∀v,g v≠0) (x z : ℝ) : 0<g x*g z := by
  let f (s : ℝ) := g ((1-s)*x+s*z)
  have hf : Continuous f := hc.comp (by fun_prop)
  have H := sign_on_chord f hf.continuousOn (fun u _ => hn _)
  simpa [f] using H

theorem expose {n} {t : Fin n→ℝ} (ht : StrictMono t) (S : Finset ℝ) (r : ℝ→ℕ)
    (cnt : (∑y∈S,r y)+1=n) {z E : ℝ} (hz : z∈S) (hE : z<E)
    (hr : ∀y∈S,0<r y) (he : ∀y∈S,y=E ∨ Even (r y)) :
    ∃ w : Fin n→ℝ,(∀x∈S,∀j<r x,jet t w x j=0) ∧ jet t w z (r z)=(r z).factorial ∧
      (∀x∈S,score t w x=0) ∧ ∀x≤E,x∉S → 0<score t w x := by
  classical
  obtain ⟨w,hz',top⟩ := unit_score ht S r cnt hz
  have hw : ∃i,w i≠0 := by
    by_contra! h
    simp [jet,h] at top; exact (by positivity : 0 < ((r z).factorial:ℝ)).ne top
  have hz0 := (he z hz).resolve_left hE.ne
  let D:=S.erase z
  have hdz : z∉D := Finset.not_mem_erase _ _
  have dz : factors D r z ≠0 := factors_ne hdz r
  have unit : smooth t w S r z*factors D r z=1 := by
    rw [smooth,if_pos hz,local_at,top,div_self (by positivity)]
    exact div_mul_cancel₀ _ dz
  refine ⟨w,hz',top,fun x hx => ?_,fun x hx hxs => ?_⟩
  · simpa [jet,score] using hz' x hx 0 (hr x hx)
  · have hdz' : x∉D := fun hh => hxs (Finset.mem_of_mem_erase hh)
    have hxz : x≠z := fun e => hxs (e ▸ hz)
    have posD : 0<factors D r x*factors D r z := by
      unfold factors;rw [←Finset.prod_mul_distrib]
      apply Finset.prod_pos; intro y hy
      obtain ⟨hyz,hys⟩ := Finset.mem_erase.mp hy
      have hxy : x≠y := fun e => hxs (e ▸ hys)
      rcases he y hys with rfl|even
      · rw [←mul_pow];exact pow_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne hx hxy)) (sub_neg.mpr hE)) _
      · exact mul_pos (even.pow_pos (sub_ne_zero.mpr hxy)) (even.pow_pos (sub_ne_zero.mpr hyz.symm))
    have ds : 0<factors S r x*factors D r z := by
      rw [←factors_split hz, mul_assoc]
      exact mul_pos (hz0.pow_pos (sub_ne_zero.mpr hxz)) posD
    have g:=nowhere_sign _ (smooth_cont t w S r hz') (nonzero_smooth ht w hw S r cnt hz') x z
    have key := mul_pos g ds
    have eq : (smooth t w S r x*smooth t w S r z)*(factors S r x*factors D r z)=score t w x := by
      rw [show (smooth t w S r x*smooth t w S r z)*(factors S r x*factors D r z)=(smooth t w S r x*factors S r x)*(smooth t w S r z*factors D r z) by ring,unit,mul_one,
        smooth,if_neg hxs,div_mul_cancel₀ _ (factors_ne hxs r)]
    exact eq ▸ key

end EndpointPrescribed
