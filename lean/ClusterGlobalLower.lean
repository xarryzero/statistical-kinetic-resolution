import ClusterBarrier

/-! Global nonnegative statistical support certificate and sharp relative local
values on the physical half-line, allowing a distinct metric support witness
and a strictly positive escape witness. -/
open Set Finset Polynomial ClusterJets ClusterBarrier
open scoped BigOperators
noncomputable section
namespace ClusterGlobalLower

def curve {n m : ℕ} (a c : Fin n→ℝ) (s b : Fin m→ℝ) (x : ℝ) :=
  expJet a c 0 x + expJet s b 0 x

/-- Quantifiers in the barrier are uniform over all configurations of r contacts.
The two input coefficient vectors are the static exposed support witness and the
static escape witness. The latter has positive margin away from the center on the
physical compactification. The output is a measured potential globally ≥0. -/
theorem globalMeasuredBarrier {n r : ℕ} (hr : 0<r) (a c e : Fin n→ℝ)
    (s : Fin (2*r+1)→ℝ) (si : Function.Injective s) (sn : ∀j,s j≤0)
    (l : ℝ) (cj : ∀m<2*r,expJet a c m 0=0) (ej : ∀m<2*r,expJet a e m 0=0)
    (tc : 0<top (r:=r) a c) (te : 0<top (r:=r) a e)
    (global : ∀x,l≤x → 0≤expJet a c 0 x)
    (margin : ∀ρ : ℝ,0<ρ → ∃m : ℝ,0<m ∧ ∀x,l≤x → ρ≤|x| → m≤expJet a e 0 x) :
    ∃ W K h : ℝ, 0<W ∧ 0<K ∧ 0<h ∧
    ∀ H : ℝ, 0<H → H≤h → ∀V : Finset ℝ,V.card=r → (∀y∈V,|y|≤H) →
    ∃ b d : Fin (2*r+1)→ℝ, ‖b‖≤K*H ∧ ‖d‖≤K*H ∧
      (∀x,l≤x → 0≤curve a c s b x+W*H*curve a e s d x) ∧
      ∀x,|x|≤H → |(curve a c s b x+W*H*curve a e s d x)-
        ((Lagrange.nodal V id).eval x)^2 * top (r:=r) a c| ≤
          ((Lagrange.nodal V id).eval x)^2*K*H := by
  obtain ⟨A,hc,Ap,hcp,mc⟩ := ClusterMoving.moveWitness hr a c s si cj
  obtain ⟨B,he,Bp,hep,me⟩ := ClusterMoving.moveWitness hr a e s si ej
  obtain ⟨E,h₁,Ep,h₁p,nearC⟩ := movingNear hr a c s sn A Ap.le
  obtain ⟨F,h₂,Fp,h₂p,nearE⟩ := movingNear hr a e s sn B Bp.le
  let ρ := min (min h₁ h₂) (min (top (r:=r) a c /E) (top (r:=r) a e / F))
  have rp : 0<ρ := lt_min (lt_min h₁p h₂p) (lt_min (div_pos tc Ep) (div_pos te Fp))
  have r1 : ρ≤h₁ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ≤h₂ := (min_le_left _ _).trans (min_le_right _ _)
  have rc : E*ρ≤top (r:=r) a c := by
    have t := (le_div_iff₀ Ep).mp (show ρ≤top (r:=r) a c/E from (min_le_right ..).trans (min_le_left ..))
    linarith
  have re : F*ρ≤top (r:=r) a e := by
    have t := (le_div_iff₀ Fp).mp (show ρ≤top (r:=r) a e/F from (min_le_right ..).trans (min_le_right ..))
    linarith
  obtain ⟨m,mp,marg⟩ := margin ρ rp
  let G := growth s 0 l
  have gn : 0≤G := growth_nonneg s 0 l
  let W := 1+2*(G*A)/m
  have wp : 0<W := by dsimp [W]; positivity
  have wc : 2*(G*A)≤W*m := by dsimp only [W]; field_simp; nlinarith
  let K := 1+A+B+E+W*(top (r:=r) a e+F)
  have kp : 0<K := by dsimp [K]; positivity
  have aK : A≤K := by dsimp only [K]; linarith [mul_pos wp (add_pos te Fp)]
  have bK : B≤K := by dsimp only [K]; linarith [mul_pos wp (add_pos te Fp)]
  have en : 0<2*(1+G*B) := by positivity
  refine ⟨W,K,min (min hc he) (min ρ (min 1 (m/(2*(1+G*B))))),wp,kp,
    lt_min (lt_min hcp hep) (lt_min rp (lt_min zero_lt_one (div_pos mp en))),?_⟩
  intro H hp hs V vc hv
  have hcH := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have heH := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrH := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu := hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdH := (le_div_iff₀ en).mp (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨b,bb,bc,bd,_⟩ := mc H hp hcH V vc hv
  obtain ⟨d,db,dc,dd,_⟩ := me H hp heH V vc hv
  have vC := fun p hp' ps x (xp : |x|≤p) => nearC H p hp hp' ps V vc hv b bb bc bd x xp
  have vE := fun p hp' ps x (xp : |x|≤p) => nearE H p hp hp' ps V vc hv d db dc dd x xp
  refine ⟨b,d,bb.trans (mul_le_mul_of_nonneg_right aK hp.le),
    db.trans (mul_le_mul_of_nonneg_right bK hp.le),?_,?_⟩
  · intro x lx
    by_cases inside : |x|≤ρ
    · let Q := ((Lagrange.nodal V id).eval x)^2
      have qn : 0≤Q := sq_nonneg _
      have cg : 0≤curve a c s b x := by
        have n := (abs_le.mp (vC ρ hrH r1 x inside)).1
        change -(Q*E*ρ)≤curve a c s b x-Q*top (r:=r) a c at n
        nlinarith only [n,mul_le_mul_of_nonneg_left rc qn]
      have eg : 0≤curve a e s d x := by
        have n := (abs_le.mp (vE ρ hrH r2 x inside)).1
        change -(Q*F*ρ)≤curve a e s d x-Q*top (r:=r) a e at n
        nlinarith only [n,mul_le_mul_of_nonneg_left re qn]
      exact add_nonneg cg (mul_nonneg (mul_nonneg wp.le hp.le) eg)
    · have bc' := (halfLineBound s b 0 l x sn lx).trans (mul_le_mul_of_nonneg_left bb gn)
      have dc' := (halfLineBound s d 0 l x sn lx).trans (mul_le_mul_of_nonneg_left db gn)
      have cm : -(G*A*H) ≤ curve a c s b x := by
        dsimp only [curve]; nlinarith only [global x lx,(abs_le.mp bc').1]
      have hm : m/2≤curve a e s d x := by
        dsimp only [curve]; nlinarith only [marg x lx (le_of_not_ge inside), (abs_le.mp dc').1,hdH,hp]
      have compare : G*A*H ≤ W*H*(m/2) := calc
        _ = (2*(G*A))*(H/2) := by ring
        _ ≤ (W*m)*(H/2) := mul_le_mul_of_nonneg_right wc (by positivity)
        _ = _ := by ring
      have pos := compare.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg wp.le hp.le))
      linarith only [cm,pos]
  · intro x xp
    let Q := ((Lagrange.nodal V id).eval x)^2
    have qn : 0≤Q := sq_nonneg _
    obtain ⟨cl,cu⟩ := abs_le.mp (vC H le_rfl (hrH.trans r1) x xp)
    obtain ⟨el,eu⟩ := abs_le.mp (vE H le_rfl (hrH.trans r2) x xp)
    change -(Q*E*H)≤curve a c s b x-Q*top (r:=r) a c at cl
    change curve a c s b x-Q*top (r:=r) a c≤Q*E*H at cu
    change -(Q*F*H)≤curve a e s d x-Q*top (r:=r) a e at el
    change curve a e s d x-Q*top (r:=r) a e≤Q*F*H at eu
    change |(curve a c s b x+W*H*curve a e s d x)-Q*top (r:=r) a c| ≤ Q*K*H
    have ebd : |curve a e s d x| ≤ Q*(top (r:=r) a e+F) := by
      have ff := mul_le_mul_of_nonneg_left hu (mul_nonneg qn Fp.le)
      apply abs_le.mpr; constructor <;> nlinarith only [el,eu,ff,mul_nonneg qn te.le]
    have cc : E+W*(top (r:=r) a e+F) ≤ K := by dsimp only [K]; linarith
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (mul_nonneg wp.le hp.le)]
    apply (add_le_add (abs_le.mpr ⟨cl,cu⟩) (mul_le_mul_of_nonneg_left ebd (mul_nonneg wp.le hp.le))).trans
    nlinarith only [mul_le_mul_of_nonneg_right cc (mul_nonneg qn hp.le)]

end ClusterGlobalLower