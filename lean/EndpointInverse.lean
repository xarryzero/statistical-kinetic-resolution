import EndpointPrescribed
import EndpointCompact
open scoped BigOperators Topology
open Filter Set EndpointContacts EndpointPrescribed EndpointFace
noncomputable section
namespace EndpointInverse

def pad {q n : ℕ} (e : Fin q→Fin n) (a : Fin q→ℝ) (j : Fin n) :=
  ∑i,if e i=j then a i else 0

theorem pad_pair {q n : ℕ} (e : Fin q→Fin n) (a : Fin q→ℝ) (f : Fin n→ℝ) :
    ∑j,pad e a j*f j=∑i,a i*f (e i) := by
  classical
  unfold pad;simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  simp [ite_mul,eq_comm]

theorem pad_jet {q n : ℕ} (e : Fin q→Fin n) (a : Fin q→ℝ) (t : Fin n→ℝ) (x : ℝ) (j : ℕ) :
    jet t (pad e a) x j=jet (t∘e) a x j := by
  simpa [jet,mul_assoc] using pad_pair e a (fun i => t i^j*Real.exp (t i*x))

theorem pad_score {q n : ℕ} (e : Fin q→Fin n) (a : Fin q→ℝ) (t : Fin n→ℝ) (x : ℝ) :
    score t (pad e a) x=score (t∘e) a x := pad_pair e a _

def affineJet {n} (t b : Fin n→ℝ) (d x : ℝ) (j : ℕ) := (if j=0 then d else 0)+jet t b x j

theorem constants {n} (t : Fin n→ℝ) (w : Fin (n+1)→ℝ) (x : ℝ) (j : ℕ) :
    affineJet t (fun i => w i.succ) (w 0) x j = jet (Fin.cons 0 t) w x j := by
  unfold affineJet jet
  rw [Fin.sum_univ_succ]
  cases j <;> simp

/-- The chosen roots include the collision centre. A fast-endpoint request
uses one additional measured channel and forces the constant coefficient to zero. -/
theorem physical {n} {t : Fin n→ℝ} (ht : StrictMono t) (hp : ∀i,0<t i)
    (S : Finset ℝ) (r : ℝ→ℕ) (fast : Bool)
    (cap : (∑y∈S,r y)+(if fast then 1 else 0)≤n) {z E : ℝ} (hz : z∈S) (hE : z<E)
    (hr : ∀y∈S,0<r y) (he : ∀y∈S,y=E ∨ Even (r y)) :
    ∃ b : Fin n→ℝ,∃d : ℝ,(∀x∈S,∀j<r x,affineJet t b d x j=0) ∧
      affineJet t b d z (r z)=(r z).factorial ∧ (∀x∈S,d+score t b x=0) ∧
      (∀x≤E,x∉S → 0<d+score t b x) ∧ (if fast then d=0 else 0<d) := by
  classical
  let s:=∑y∈S,r y
  cases fast with
  | true =>
    have H : s+1≤n := by simpa [s] using cap
    let e:=Fin.castLE H
    let τ:=t∘e
    have hm : StrictMono τ := fun _ _ h => ht h
    obtain ⟨w,h0,h1,h2,h3⟩ := expose hm S r rfl hz hE hr he
    refine ⟨pad e w,0,?_,?_,?_,?_,by simp⟩
    · intro x hx j hj;simpa [affineJet,pad_jet,τ] using h0 x hx j hj
    · simpa [affineJet,pad_jet,τ] using h1
    · intro x hx;simpa [pad_score,τ] using h2 x hx
    · intro x hx hn;simpa [pad_score,τ] using h3 x hx hn
  | false =>
    have H : s≤n := by simpa [s] using cap
    let e:=Fin.castLE H
    let τ : Fin (s+1)→ℝ := Fin.cons 0 (fun i => t (e i))
    have hm : StrictMono τ := by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j => exact hp (e j)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j => exact ht (Fin.succ_lt_succ_iff.mp hij)
    obtain ⟨w,h0,h1,h2,h3⟩ := expose hm S r rfl hz hE hr he
    let b := pad e (fun i => w i.succ)
    have js (x : ℝ) (j : ℕ) : affineJet t b (w 0) x j=jet τ w x j := by
      unfold affineJet b;rw [pad_jet];exact constants _ w x j
    have ss (x : ℝ) : w 0+score t b x=score τ w x := by simpa [affineJet,jet,score] using js x 0
    have hw : ∃i,w i≠0 := by
      by_contra! h
      simp [jet,h] at h1
      exact (by positivity : 0<((r z).factorial:ℝ)).ne h1
    have zero := finite_and_infinite hm w hw S r h0
    have cw : w 0≠0 := by intro eq;simp [s,eq] at zero
    have limit:=limit_at_infinity hm (by simp [τ]) w
    have W : 0≤w 0 := by
      apply ge_of_tendsto limit
      filter_upwards [eventually_ge_atTop (-E)] with k hk
      have le : -k≤E := by linarith
      have eq : (∑i,w i*Real.exp (-(τ i)*k))=score τ w (-k) := by simp [score]
      rw [eq]
      by_cases h : -k∈S
      · exact (h2 _ h).ge
      · exact (h3 _ le h).le
    exact ⟨b,w 0,fun x hx j hj => (js _ _).trans (h0 x hx j hj),(js _ _).trans h1,
      fun x hx => (ss x).trans (h2 x hx),fun x hx h => (ss x).symm ▸ h3 x hx h,lt_of_le_of_ne W cw.symm⟩

end EndpointInverse