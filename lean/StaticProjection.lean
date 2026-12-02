import CompactEscape
import Mathlib.Analysis.InnerProductSpace.Projection
open Set Metric
open scoped BigOperators
noncomputable section
namespace StaticProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The quotient supporting functional lifts to a unit-ball test on the raw
whitened data. The optimal nuisance correction attains the *same* value. -/
theorem match_plan (N : Submodule ℝ E) (V : E) (R : Set E) (S : Set Nᗮ)
    (hs : IsCompact S) (hn : S.Nonempty)
    (e : Nᗮ →L[ℝ] ℝ) (level : ∀ x ∈ S, e x=1)
    (top : 0 < e (Nᗮ.orthogonalProjection V))
    (origin : ∀ x ∈ S, (∃ h : ℝ, 0<h ∧ x=h • Nᗮ.orthogonalProjection V) ∨
      ∃ y ∈ R, ∃ h : ℝ, 0<h ∧ x=h • Nᗮ.orthogonalProjection y)
    (generates : ∀ y ∈ R, Nᗮ.orthogonalProjection y ∈ MeasuredCone.closedCone S) :
    let D := infDist (-(Nᗮ.orthogonalProjection V)) (MeasuredCone.closedCone S)
    ∃ b : E →L[ℝ] ℝ, (∀ y, b y ≤ ‖y‖) ∧ (∀ x ∈ N, b x=0) ∧
      (∀ y ∈ R, 0≤b y) ∧ b V=D ∧ 0<D ∧
      ∃ m, m+1 ≤ Module.finrank ℝ Nᗮ ∧ ∃ w : Fin m→ℝ, ∃ y : Fin m→E,
      (∀ i, 0<w i ∧ y i∈R ∧ b (y i)=0) ∧ ∃ l ∈ N, ‖V+l+∑ i,w i • y i‖=D := by
  let P := Nᗮ.orthogonalProjection
  let T := MeasuredCone.closedCone S
  let v := P V
  have nonneg : ∀ x ∈ T, 0 ≤ e x := MeasuredCone.cone_positive e (fun x hx => (level x hx).ge.trans' zero_le_one)
  have out : -v ∉ T := by intro h; have j := nonneg _ h; rw [map_neg] at j; change 0 < e v at top; linarith
  have co : Convex ℝ {x | MeasuredCone.SumCone S x} := by
    intro x hx y hy a b ha hb _; exact .add (.scale a ha hx) (.scale b hb hy)
  have sc (s : ℝ) (h : 0 ≤ s) (x : Nᗮ) (hx : x ∈ T) : s • x ∈ T :=
    map_mem_closure (continuous_id'.const_smul s) hx (fun _ hh => MeasuredCone.SumCone.scale s h hh)
  obtain ⟨t,B,ht,hd,he,hB,hv,hBt,hT⟩ := NormConeDual.attained isClosed_closure co.closure
    (subset_closure (MeasuredCone.SumCone.zero : MeasuredCone.SumCone S 0)) sc v out
  let b := B.comp P
  have bnd (x : E) : b x ≤ ‖x‖ := by
    calc
      _ ≤ ‖B (P x)‖ := le_abs_self _
      _ ≤ ‖P x‖ := by simpa [hB] using B.le_opNorm (P x)
      _ ≤ ‖x‖ := (P.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right Nᗮ.orthogonalProjection_norm_le (norm_nonneg x))
  have kern : LinearMap.ker (P : E →ₗ[ℝ] Nᗮ) = N := by
    exact (Submodule.ker_orthogonalProjection (K := Nᗮ)).trans (Submodule.orthogonal_orthogonal N)
  have Bn : (B : Nᗮ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun h v
    change B v=0 at hz
    linarith
  have dim : 0 < Module.finrank ℝ Nᗮ := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero Bn
    omega
  refine ⟨b,bnd,?_,fun x hx => hT _ (generates x hx),hv,hd,?_⟩
  · intro x hx
    have z : P x=0 := by change x ∈ LinearMap.ker (P : E →ₗ[ℝ] Nᗮ); rwa [kern]
    change B (P x)=0
    rw [z,map_zero]
  have lift (n : ℕ) (w : Fin n→ℝ) (y : Fin n→E) (eqn : ∑ i, w i • P (y i)=t) :
      ∃ l ∈ N, ‖V+l+∑ i,w i • y i‖=infDist (-v) T := by
    let X := V+∑ i,w i • y i
    have pX : P X=v+t := by simp only [X,map_sum,map_add,map_smul,eqn]; rfl
    refine ⟨(P X:E)-X,?_,?_⟩
    · have hh := Nᗮ.sub_orthogonalProjection_mem_orthogonal X
      rw [Submodule.orthogonal_orthogonal] at hh
      simpa only [neg_sub] using N.neg_mem hh
    · rw [show V+((P X:E)-X)+(∑ i,w i • y i)=(P X:E) by dsimp [X]; abel]
      change ‖P X‖=_
      rw [pX]; exact he
  rcases CompactEscape.sharp_contacts S hs hn e B level
    (fun x hx => hT _ (subset_closure (MeasuredCone.SumCone.gen hx))) Bn ht hBt with zero|cfg
  · refine ⟨0,dim,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_⟩
    apply lift; simp [zero]
  · obtain ⟨m,hm,w,x,wp,hx,eqn⟩ := cfg
    have loc (i : Fin m) : ∃ y ∈ R, ∃ h : ℝ, 0<h ∧ x i=h • P y := by
      rcases origin _ (hx i).1 with ⟨d,dp,de⟩|remote
      · have zz := (hx i).2
        rw [de,map_smul,smul_eq_mul] at zz
        change d*B v=0 at zz
        have pos : 0<B v := by linarith
        exact False.elim ((mul_pos dp pos).ne' zz)
      · exact remote
    choose y yh c cp eqy using loc
    refine ⟨m,hm,fun i=>w i*c i,y,?_,?_⟩
    · intro i
      have hh := (hx i).2
      rw [eqy,map_smul,smul_eq_mul] at hh
      exact ⟨mul_pos (wp _) (cp _),yh _,(mul_eq_zero.mp hh).resolve_left (cp _).ne'⟩
    · apply lift; simpa only [mul_smul,←eqy] using eqn
end StaticProjection
