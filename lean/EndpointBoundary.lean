import EndpointRaw
open scoped BigOperators InnerProductSpace Topology
open EndpointProjection EndpointSubgrid EndpointPhysical EndpointAperture EndpointRaw
noncomputable section
namespace EndpointBoundary
variable {N : Type*} [Fintype N]
theorem overcomplete_zero {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix N J ℝ) (dim : Fintype.card N<Fintype.card J) : (A.transpose*B).det=0 := by
  classical
  have H := EndpointBinet.cauchy_binet A B
  have hn (p : J → N) : ¬ Function.Injective p := fun h => (not_le_of_gt dim) (Fintype.card_le_of_injective p h)
  have hz (p : J → N) : EndpointBinet.minorRows A p=0 := by
    obtain ⟨i,j,he,hn'⟩ : ∃ i j, p i=p j ∧ i≠j := by simpa [Function.Injective] using hn p
    exact Matrix.det_zero_of_row_eq hn' (by ext k; simp [he])
  simp only [hz,zero_mul,Finset.sum_const_zero] at H
  exact (mul_eq_zero.mp H.symm).resolve_left (by positivity)

theorem minimal_cosine {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : Fintype.card N=m+1)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : pair (ray m t sc) x y=1 := by
  let L := lower m t sc
  let A := remote m t sc (![x,y] : Fin 2 → ℝ)
  have hr : 0<(L.transpose*L).det := rank hm ht hp hw (by omega)
  have hh := determinant L A A (isUnit_iff_ne_zero.mpr hr.ne')
  rw [overcomplete_zero _ _ (by simp [dim]),eq_comm] at hh
  have hv := (mul_eq_zero.mp hh).resolve_left hr.ne'
  change ((EndpointProjection.residual (lower m t sc) (remote m t sc (![x,y] : Fin 2 → ℝ))).transpose *
      EndpointProjection.residual (lower m t sc) (remote m t sc (![x,y] : Fin 2 → ℝ))).det=0 at hv
  rw [kernel,Matrix.det_fin_two] at hv
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,gram] at hv
  let X:=ray m t sc x
  let Y:=ray m t sc y
  change ⟪X,X⟫_ℝ*⟪Y,Y⟫_ℝ-⟪X,Y⟫_ℝ*⟪Y,X⟫_ℝ=0 at hv
  rw [real_inner_comm Y X,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hv
  have hxy : 0<⟪X,Y⟫_ℝ := ray_pos hm ht hp hw dim.ge hx hy
  have hD : ‖X‖*‖Y‖=⟪X,Y⟫_ℝ := by
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hxy.le).mp
    rw [mul_pow,← sub_eq_zero]; convert hv using 1; rw [real_inner_comm X Y]; ring
  rw [pair_formula]; change ⟪X,Y⟫_ℝ/(‖X‖*‖Y‖)=1; rw [hD,div_self hxy.ne']

theorem raw_minimal_cosine {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : Fintype.card N=m+1)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : pair (phys m t sc) x y=1 := by
  have h := minimal_cosine hm ht hp hw dim hx hy
  have hr := isUnit_iff_ne_zero.mpr (rank hm ht hp hw (by omega : m≤Fintype.card N)).ne'
  simpa only [pair,physical_factor hr hx,physical_factor hr hy,unit_scale _ (scale_pos hm hx),
    unit_scale _ (scale_pos hm hy)] using h

theorem fixed_strict {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N)
    {x y : ℝ} (hx : 0≤x) (hxy : x<y) : 0<pair (phys m t sc) x y ∧ pair (phys m t sc) x y<1 := by
  have hr := isUnit_iff_ne_zero.mpr (rank hm ht hp hw (by omega : m≤Fintype.card N)).ne'
  have hpair : pair (ray m t sc) x y=pair (phys m t sc) x y := by
    rw [pair,pair,physical_factor hr hx,physical_factor hr (hx.trans hxy.le),unit_scale _ (scale_pos hm hx),
      unit_scale _ (scale_pos hm (hx.trans hxy.le))]
  rw [←hpair]
  let U := fun i : Set.Ici (0:ℝ) => ray m t sc i
  have pos (i j : Set.Ici (0:ℝ)) : 0<gram U i j := ray_pos hm ht hp hw (by omega) i.property j.property
  have hn (i : Set.Ici (0:ℝ)) : U i≠0 := by
    intro e; have P := pos i i; rw [gram,e,inner_zero_left] at P; exact (lt_irrefl _ P)
  let a : Set.Ici (0:ℝ):=⟨x,hx⟩
  let b : Set.Ici (0:ℝ):=⟨(x+y)/2,by change (0:ℝ)≤(x+y)/2; linarith⟩
  let c : Set.Ici (0:ℝ):=⟨y,hx.trans hxy.le⟩
  have t3 := outward U hn pos (fun i _ _ => ray_order hm ht hp hw dim i.property)
    (a:=a) (b:=b) (c:=c) (by change x<(x+y)/2; linarith) (by change (x+y)/2<y; linarith)
  change 0<pair U a c ∧ pair U a c<1
  refine ⟨?_,t3.1.trans_le (pair_le_one U hn a b)⟩
  rw [pair_formula];exact div_pos (pos a c) (mul_pos (norm_pos_iff.mpr (hn a)) (norm_pos_iff.mpr (hn c)))
end EndpointBoundary