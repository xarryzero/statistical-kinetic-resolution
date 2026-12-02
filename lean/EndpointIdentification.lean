import EndpointRealization
open scoped BigOperators InnerProductSpace
open Set EndpointFace EndpointPrescribed EndpointInverse EndpointRealization EndpointPhysical ExponentialConfluence
noncomputable section
namespace EndpointIdentification

theorem interpolate {n} {t : Fin n→ℝ} (ht : StrictMono t) (S : Finset ℝ) (r : ℝ→ℕ)
    (h : ∑y∈S,r y≤n) (d : ℝ) (value : ℝ→ℕ→ℝ) :
    ∃b : Fin n→ℝ,∀x∈S,∀j<r x,affineJet t b d x j=value x j := by
  have h' : (jetConditions S r).card≤n := by rwa [EndpointContacts.count_conditions]
  let e:=Fin.castLE h'
  let v (x : ℝ) (j : ℕ) := value x j - (if j=0 then d else 0)
  obtain ⟨w,hw⟩:=prescribed_jet_interpolation ht S r h' v
  refine ⟨pad e w,?_⟩
  intro x hx j hj;rw [affineJet,pad_jet]
  have HH := hw x hx j hj
  change jet (t∘e) w x j=v x j at HH
  rw [HH];unfold v;ring

theorem separate {n M : ℕ} {t : Fin n→ℝ} (ht : StrictMono t) {S : Finset ℝ}
    (r : ℝ→ℕ) (hcap : ∑y∈S,r y≤n) {z : ℝ} (hz : z∈S) (hM : r z=M)
    (hr : ∀y∈S,0<r y) (Lval : ℕ→ℝ) (values : Option ℝ→ℝ) :
    ∃b : E n,(∀j : Fin (M-1),⟪b,derivative t z (j.val+1)⟫_ℝ=Lval (j.val+1)) ∧
      (∀o : Option ℝ,(∀x,o=some x → x∈S ∧ x≠z) → ⟪b,site t z o⟫_ℝ=values o) := by
  classical
  let v (y : ℝ) (j : ℕ) := if y=z then
    (if j=0 then 0 else (-1:ℝ)^j*(j.factorial:ℝ)*Lval j) else values (some y)
  obtain ⟨u,hu⟩ := interpolate ht S r hcap (values none) v
  have cen : values none+score t u z=0 := by simpa [affineJet,jet,score,v] using hu z hz 0 (hr z hz)
  refine ⟨vec u,?_,?_⟩
  · intro j;rw [dot_jet (d:=values none) t u (by omega),hu z hz _ (by rw [hM];omega)]
    simp only [v,if_pos rfl,if_neg (Nat.succ_ne_zero _)]
    have neg : (-1:ℝ)^(j.val+1)*(-1:ℝ)^(j.val+1)=1 := by rw [←mul_pow];norm_num
    field_simp;linear_combination ((j.val+1).factorial:ℝ)*(Lval (j.val+1))*neg
  · intro o ho;rw [dot_site t u cen]
    cases o with
    | none => simp
    | some x =>
      obtain ⟨hs,hn⟩:=ho x rfl
      simpa [affineJet,jet,score,v,hn] using hu x hs 0 (hr x hs)

/-- From equality of two raw correction vectors, subtract their amplitudes
and lower Taylor coefficients. The homogeneous relation forces every difference to vanish. -/
theorem unique_coefficients {n M q : ℕ} {t : Fin n→ℝ} (ht : StrictMono t) {S : Finset ℝ}
    (r : ℝ→ℕ) (hcap : ∑y∈S,r y≤n) {z : ℝ} (hz : z∈S) (hM : r z=M) (hr : ∀y∈S,0<r y)
    (xs : Fin q→Option ℝ) (hx : Function.Injective xs) (hs : ∀i x,xs i=some x → x∈S ∧ x≠z)
    (l : Fin (M-1)→ℝ) (a : Fin q→ℝ)
    (eq : (∑j,l j • derivative t z (j.val+1))+(∑i,a i • site t z (xs i))=0) :
    (∀j,l j=0) ∧ ∀i,a i=0 := by
  classical
  have H (L : ℕ→ℝ) (V : Option ℝ→ℝ) : (∑j,l j*L (j.val+1))+(∑i,a i*V (xs i))=0 := by
    obtain ⟨b,bl,bx⟩:=separate ht r hcap hz hM hr L V
    have he:=congrArg (fun v => ⟪b,v⟫_ℝ) eq
    simp only [inner_add_right,inner_sum,real_inner_smul_right,inner_zero_right] at he
    simpa only [bl,bx _ (hs _)] using he
  constructor
  · intro j
    have h:=H (fun u => if u=j.val+1 then 1 else 0) (fun _=>0)
    simpa [mul_ite,Fin.val_inj] using h
  · intro i
    have h:=H (fun _=>0) (fun o => if o=xs i then 1 else 0)
    simpa [mul_ite,hx.eq_iff] using h

end EndpointIdentification