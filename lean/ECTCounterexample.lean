import ClusterJetCriterion
import KernelDesign
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set Metric Finset
open scoped InnerProductSpace
noncomputable section
namespace ECTCounterexample
abbrev E := EuclideanSpace ℝ (Fin 3)
def triple (a b c : ℝ) : E := (WithLp.equiv 2 _).symm ![a,b,c]
def e := triple 1 0 0
def v := triple 0 1 1
def w := triple 0 0 6
def b := triple 0 (6/5) (3/5)
def f (y : ℝ) : E := y • e+y^2 • v+y^3 • w
def K := Icc (-(1/2):ℝ) (1/2)
def J := KernelDesign.B f univ

theorem inner3 (a b c x y z : ℝ) :
    ⟪triple a b c,triple x y z⟫_ℝ=a*x+b*y+c*z := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change x*a+y*b+z*c=_
  ring

theorem coordinates (y : ℝ) : f y=triple y (y^2) (y^2+6*y^3) := by
  ext i;fin_cases i <;> simp [f,e,v,w,triple]
  ring

theorem derivative (x : ℝ) : deriv f x= e+(2*x) • v+(3*x^2) • w := by
  have h := (((hasDerivAt_id x).smul_const e).add (((hasDerivAt_id x).pow 2).smul_const v)).add
    (((hasDerivAt_id x).pow 3).smul_const w)
  simpa [f] using h.deriv

theorem jets : J 1=e ∧ J 2=v := by
  have ff : deriv f=fun x=>e+(2*x) • v+(3*x^2) • w := funext derivative
  have d2 : deriv (deriv f) 0=(2:ℝ) • v := by
    rw [ff]
    have hv := ((hasDerivAt_id (0:ℝ)).const_mul 2).smul_const v
    have hw := (((hasDerivAt_id (0:ℝ)).pow 2).const_mul 3).smul_const w
    simpa using (((hasDerivAt_const (0:ℝ) e).add hv).add hw).deriv
  constructor
  · simp [J,KernelDesign.B,ClusterBanachTaylor.J,iteratedDerivWithin_univ,derivative]
  · simp [J,KernelDesign.B,ClusterBanachTaylor.J,iteratedDerivWithin_univ,
      iteratedDeriv_succ,iteratedDeriv_zero,d2,Nat.factorial,smul_smul]

theorem centre : f 0=0 := by simp [f]

theorem face (y : ℝ) : ⟪b,f y-f 0⟫_ℝ=(9/5)*y^2*(1+2*y) := by
  rw [centre,sub_zero,coordinates,b,inner3];ring

theorem face_positive {y : ℝ} (hy : y∈K) : 0≤⟪b,f y-f 0⟫_ℝ := by
  rw [face]
  have h := hy.1
  change -(1/2:ℝ)≤y at h
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

theorem annihilation (q : E) (zero : ⟪q,e⟫_ℝ=0) :
    PhysicalCollision.nuisance 2 J ≤ LinearMap.ker (innerSL ℝ q).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,p,l,rfl⟩
  have k : j=1 := by omega
  change ⟪q,J j⟫_ℝ=0
  rw [k,jets.1,zero]

def step : E := (2/5:ℝ) • e+(4/5:ℝ) • (f (-(1/2))-f 0)

theorem exposed : v+step=b ∧ ⟪b,b⟫_ℝ=9/5 ∧ ⟪b,v⟫_ℝ=9/5 ∧ ⟪v,v⟫_ℝ=2 := by
  constructor
  · rw [step,centre,sub_zero,coordinates]
    ext i;fin_cases i <;> norm_num [b,e,v,triple]
  · unfold v b
    simp only [inner3]
    norm_num

def N := PhysicalCollision.nuisance 2 J
def T := MeasuredCone.closedCone ((N:Set E)∪PhysicalCollision.changes K f 0)
def g := PhysicalCollision.gamma 2 J K f 0

theorem hits : step∈T := by
  have en : e∈N := Submodule.subset_span ⟨1,by decide,by decide,jets.1.symm⟩
  let S : Set E := (N:Set E) ∪ PhysicalCollision.changes K f 0
  have g1 : MeasuredCone.SumCone S e := MeasuredCone.SumCone.gen (show e∈S from Or.inl en)
  have hy : (-(1/2):ℝ)∈K := by norm_num [K]
  have g2 : MeasuredCone.SumCone S (f (-(1/2))-f 0) := MeasuredCone.SumCone.gen
      (show (f (-(1/2))-f 0)∈S from Or.inr ⟨_,hy,rfl⟩)
  exact subset_closure (show MeasuredCone.SumCone S step from MeasuredCone.SumCone.add
      (MeasuredCone.SumCone.scale (2/5) (by norm_num) g1) (MeasuredCone.SumCone.scale (4/5) (by norm_num) g2))

theorem cone_halfspace : ∀t∈T,0≤⟪b,t⟫_ℝ := by
  have be : ⟪b,e⟫_ℝ=0 := by unfold b e;rw [inner3];norm_num
  apply MeasuredCone.cone_positive (S:=(N:Set E)∪PhysicalCollision.changes K f 0) (innerSL ℝ b)
  rintro t (nt|⟨y,hy,rfl⟩)
  · exact (show ⟪b,t⟫_ℝ=0 from annihilation b be nt).ge
  · exact face_positive hy

theorem distance : g=‖b‖ := by
  have mem := hits
  have nn := cone_halfspace
  have bn : b≠0 := by
    intro h
    have H := exposed.2.1
    rw [h,inner_zero_left] at H
    norm_num at H
  have pp := norm_pos_iff.mpr bn
  change infDist (-(J 2)) T=_
  rw [jets.2]
  apply le_antisymm
  · calc
      _ ≤ dist (-v) step := infDist_le_dist_of_mem mem
      _ = ‖b‖ := by rw [dist_eq_norm,show -v-step= -(v+step) by abel,norm_neg,exposed.1]
  · apply (le_infDist ⟨_,mem⟩).mpr
    intro t ht
    rw [dist_eq_norm,show -v-t= -(v+t) by abel,norm_neg]
    apply le_of_mul_le_mul_left _ pp
    calc
      ‖b‖*‖b‖ = ⟪b,b⟫_ℝ := by rw [real_inner_self_eq_norm_sq,pow_two]
      _ ≤ ⟪b,v+t⟫_ℝ := by rw [inner_add_right,exposed.2.1,exposed.2.2.1];linarith only [nn t ht]
      _ ≤ _ := real_inner_le_norm _ _

theorem global_sq : g^2=9/5 := by rw [distance,←real_inner_self_eq_norm_sq];exact exposed.2.1

theorem local_orthogonal : v∈Nᗮ := by
  have ve : ⟪v,e⟫_ℝ=0 := by unfold v e;rw [inner3];norm_num
  intro y hy
  exact (real_inner_comm v y).trans (show ⟪v,y⟫_ℝ=0 from annihilation v ve hy)

theorem local_sq : ‖Nᗮ.orthogonalProjection (J 2)‖^2=2 := by
  let x : Nᗮ := ⟨v,local_orthogonal⟩
  have ip := Nᗮ.orthogonalProjection_mem_subspace_eq_self x
  have first := congrArg (fun z:E=>‖Nᗮ.orthogonalProjection z‖^2) jets.2
  have second := congrArg (fun z:Nᗮ=>‖z‖^2) ip
  exact first.trans (second.trans ((real_inner_self_eq_norm_sq v).symm.trans exposed.2.2.2))

theorem extremes : g^2=9/5 ∧ ‖Nᗮ.orthogonalProjection (J 2)‖^2=2 ∧
    ‖Nᗮ.orthogonalProjection (J 2)‖^2/g^2=10/9 := by
  refine ⟨global_sq,local_sq,?_⟩
  rw [local_sq,global_sq];norm_num

end ECTCounterexample
