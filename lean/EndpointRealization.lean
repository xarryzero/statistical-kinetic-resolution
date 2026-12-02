import EndpointInverse
import EndpointPhysical
import CovarianceRealization

open scoped BigOperators Topology InnerProductSpace
open Filter Set EndpointPrescribed EndpointFace EndpointInverse EndpointPhysical
noncomputable section
namespace EndpointRealization

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def site {n} (t : Fin n→ℝ) (z : ℝ) (x : Option ℝ) : E n :=
  vec (fun i => ((x.map (fun y => Real.exp (t i*y))).getD 0)-Real.exp (t i*z))
def derivative {n} (t : Fin n→ℝ) (z : ℝ) (j : ℕ) : E n :=
  vec (fun i => (-t i)^j*Real.exp (t i*z)/(j.factorial:ℝ))
def domain (E' : ℝ) (o : Option ℝ) : Prop := ∀y,o=some y → y≤E'
def contact (S : Finset ℝ) (fast : Bool) (z : ℝ) (o : Option ℝ) : Prop :=
  match o with | none => fast=true | some y => y∈S ∧ y≠z

theorem dot {n} (b f : Fin n→ℝ) : ⟪vec b,vec f⟫_ℝ=∑i,b i*f i := by
  rw [PiLp.inner_apply];apply Finset.sum_congr rfl;intro i _;exact mul_comm _ _

theorem dot_site {n} (t b : Fin n→ℝ) {d z : ℝ} (h : d+score t b z=0) (u : Option ℝ) :
    ⟪vec b,site t z u⟫_ℝ=d+(u.map (score t b)).getD 0 := by
  cases u with
  | none =>
    rw [site,dot];simp [mul_neg,Finset.sum_neg_distrib];unfold score at h;linarith
  | some y =>
    rw [site,dot];simp only [Option.map_some,Option.getD_some,mul_sub,Finset.sum_sub_distrib]
    unfold score at *; dsimp;linarith

theorem dot_jet {n} (t b : Fin n→ℝ) {d z : ℝ} {j : ℕ} (hj : 0<j) :
    ⟪vec b,derivative t z j⟫_ℝ=(-1:ℝ)^j*affineJet t b d z j/(j.factorial:ℝ) := by
  rw [derivative,dot,affineJet,if_neg (Nat.ne_of_gt hj),zero_add,EndpointPrescribed.jet,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [neg_eq_neg_one_mul (t i),mul_pow];ring

def feasible {n} (t : Fin n→ℝ) (z E' : ℝ) (M : ℕ) : Set (E n) :=
  closure {X | ∃ q : ℕ,∃ xs : Fin q→Option ℝ,∃ a : Fin q→ℝ,∃ l : Fin (M-1)→ℝ,
    (∀i,domain E' (xs i)) ∧ (∀i,0≤a i) ∧ X=derivative t z M+
      (∑ j,l j • derivative t z (j.val+1))+(∑ i,a i • site t z (xs i))}

/-- Any feasible positive amplitudes on the prescribed physical contacts yield
the unique minimum residual under an explicitly constructed precision. The
comparison class includes limits of finite residuals with arbitrary lower jets. -/
theorem realize {n M q : ℕ} {t : Fin n→ℝ} (ht : StrictMono t) (hp : ∀i,0<t i)
    (S : Finset ℝ) (r : ℝ→ℕ) (fast : Bool)
    (cap : (∑y∈S,r y)+(if fast then 1 else 0)≤n) {z E' : ℝ} (hz : z∈S) (hE : z<E')
    (hr : ∀y∈S,0<r y) (he : ∀y∈S,y=E' ∨ Even (r y)) (hM : r z=M)
    (xs : Fin q→Option ℝ) (a : Fin q→ℝ) (ha : ∀i,0≤a i)
    (hx : ∀i,contact S fast z (xs i)) (hd : ∀i,domain E' (xs i)) :
    let R := derivative t z M+∑i,a i • site t z (xs i)
    ∃ b : E n, let W:=CovarianceRealization.metric b R
      (∀x,x≠0 → 0<⟪x,W x⟫_ℝ) ∧ W R=b ∧ R∈feasible t z E' M ∧
      (∀x∈feasible t z E' M,1≤⟪x,W x⟫_ℝ ∧ (⟪x,W x⟫_ℝ=1 ↔ x=R)) ∧
      (∀o,domain E' o → o≠some z → (⟪b,site t z o⟫_ℝ=0 ↔ contact S fast z o)) := by
  classical
  obtain ⟨v,d,hj,top,hzero,positive,hinf⟩ := physical ht hp S r fast cap hz hE hr he
  let b:=vec v
  let R:=derivative t z M+∑i,a i • site t z (xs i)
  have cen:=hzero z hz
  have Mp : 0<M := hM ▸ hr z hz
  have even : Even M := hM ▸ (he z hz).resolve_left hE.ne
  have tt : ⟪b,derivative t z M⟫_ℝ=1 := by
    rw [dot_jet (d:=d) t v Mp,←hM,top,hM,even.neg_one_pow,one_mul,div_self (by positivity)]
  have low (j : Fin (M-1)) : ⟪b,derivative t z (j.val+1)⟫_ℝ=0 := by
    rw [dot_jet (d:=d) t v (by omega),hj z hz _ (by rw [hM];omega),mul_zero,zero_div]
  have dne : 0≤d := by cases fast <;> simp at hinf <;> linarith
  have nn (o : Option ℝ) (ho : domain E' o) : 0≤⟪b,site t z o⟫_ℝ := by
    rw [dot_site t v cen]
    cases o with
    | none => simpa using dne
    | some y =>
      by_cases e : y∈S
      · exact (hzero y e).ge
      · exact (positive y (ho y rfl) e).le
  have sites (o : Option ℝ) (ho : domain E' o) (no : o≠some z) :
      ⟪b,site t z o⟫_ℝ=0 ↔ contact S fast z o := by
    rw [dot_site t v cen]
    cases o with
    | none => cases fast <;> simp_all [contact,ne_of_gt]
    | some y =>
      have ne : y≠z := fun e => no (e ▸ rfl)
      by_cases e : y∈S <;> simp [contact,ne,e,hzero,show y∉S → d+score t v y≠0 from fun hn => (positive y (ho y rfl) hn).ne']
  have bR : ⟪b,R⟫_ℝ=1 := CovarianceRealization.pair_residual Finset.univ a (fun i => site t z (xs i)) b _ tt (by
    intro i _;apply (sites _ (hd i) _).mpr (hx i)
    intro e; have h := hx i;rw [e] at h;exact h.2 rfl)
  have mem : R∈feasible t z E' M := subset_closure ⟨q,xs,a,fun _=>0,hd,ha,by simp [R]⟩
  have bound : feasible t z E' M ⊆ {x|1≤⟪b,x⟫_ℝ} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.inner continuous_id))
    rintro _ ⟨p,y,f,l,dy,fy,rfl⟩
    simp only [Set.mem_setOf_eq,id_eq,inner_add_right,inner_sum,real_inner_smul_right,low,tt,mul_zero,Finset.sum_const_zero,add_zero,le_add_iff_nonneg_right]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (fy i) (nn _ (dy i)))
  exact ⟨b,fun _ h => CovarianceRealization.positive_definite bR h,CovarianceRealization.metric_residual bR,mem,
    fun x hx' => CovarianceRealization.least_norm_unique bR (bound hx'),sites⟩

end EndpointRealization