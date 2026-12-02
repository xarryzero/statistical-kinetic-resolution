import EndpointCone
open scoped InnerProductSpace
open Set EndpointAperture EndpointProjection EndpointRaw EndpointPhysical EndpointSubgrid EndpointCone
noncomputable section
namespace EndpointAngle
variable {N : Type*} [Fintype N]

theorem positive {m} (hm : Even (m+1)) {t sc : N→ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+1≤Fintype.card N)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0<gram (phys m t sc) x y := by
  have H := raw_tp (p:=1) hm ht hp hw (x:=fun _=>x) (y:=fun _=>y)
    (fun i j h => ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h)).elim)
    (fun i j h => ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h)).elim)
    (fun _ => hx) (fun _ => hy) dim
  simpa [Matrix.det_fin_one] using H

theorem order {m} (hm : Even (m+1)) {t sc : N→ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N)
    {x y z : ℝ} (hx : 0≤x) (xy : x<y) (yz : y<z) :
    gram (phys m t sc) x z*gram (phys m t sc) y y<gram (phys m t sc) x y*gram (phys m t sc) y z := by
  have H:= raw_tp hm ht hp hw (two_order xy) (two_order yz) (two_nonneg hx (hx.trans xy.le))
    (two_nonneg (hx.trans xy.le) (hx.trans (xy.trans yz).le)) dim
  simpa [Matrix.det_fin_two,sub_pos] using H

theorem monotonicity {m} (hm : Even (m+1)) {t sc : N→ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N) :
    StrictMonoOn (pair (phys m t sc) 1) (Icc 0 1) ∧ StrictAntiOn (pair (phys m t sc) 1) (Ici 1) := by
  let U:=fun i : Ici (0:ℝ) => phys m t sc i
  let one' : Ici (0:ℝ) := ⟨1,(zero_le_one : (0:ℝ)≤1)⟩
  have p (i j : Ici (0:ℝ)) : 0<gram U i j := positive hm ht hp hw (by omega) i.property j.property
  have hn (i : Ici (0:ℝ)) : U i≠0 := by intro h; have P:=p i i; simp [gram,h] at P
  have o (a b c : Ici (0:ℝ)) (ab:a<b) (bc:b<c) := outward U hn p (fun i _ _ => order hm ht hp hw dim i.property) ab bc
  have self : pair U one' one'=1 := by rw [pair,real_inner_self_eq_norm_sq,unit_norm (hn _),one_pow]
  constructor
  · intro x hx y hy hxy
    let i : Ici (0:ℝ):=⟨x,hx.1⟩
    let j : Ici (0:ℝ):=⟨y,hy.1⟩
    change pair U one' i<pair U one' j
    rcases hy.2.lt_or_eq with h|h
    · rw [pair_comm U one' i,pair_comm U one' j]; exact (o i j one' hxy h).2
    · have eq : j=one' := Subtype.ext h
      rw [eq,self,pair_comm U one' i];exact (EndpointBoundary.fixed_strict hm ht hp hw dim hx.1 (hxy.trans_eq h)).2
  · intro x hx y hy hxy
    let i : Ici (0:ℝ):=⟨x,(zero_le_one : (0:ℝ)≤1).trans hx⟩
    let j : Ici (0:ℝ):=⟨y,(zero_le_one : (0:ℝ)≤1).trans hy⟩
    change pair U one' j<pair U one' i
    rcases (show (1:ℝ)≤x from hx).lt_or_eq with h|h
    · exact (o one' i j h hxy).1
    · have eq : i=one' := Subtype.ext h.symm
      rw [eq,self];exact (EndpointBoundary.fixed_strict hm ht hp hw dim zero_le_one (h.trans_lt hxy)).2

theorem minimum {m} (hm : Even (m+1)) {t sc : N→ℝ} (ht : Function.Injective t)
    (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N) {T : ℝ} (hT : 1≤T) :
    let U:=phys m t sc
    IsLeast {a : ℝ | ∃w∈closedSpan (U '' interiorSites T),‖w‖=1 ∧ a=⟪unit (U 1),w⟫_ℝ}
      (min (pair U 1 0) (pair U 1 T)) := by
  dsimp only
  rw [←raw_closed hm ht hp hw (by omega) hT]
  let U:=fun i : Icc (0:ℝ) T => phys m t sc i
  let o:=EndpointPhysical.centre T hT
  let l:=EndpointPhysical.left T hT
  let u:=EndpointPhysical.right T hT
  let c:=min (pair U o l) (pair U o u)
  have p (i j : Icc (0:ℝ) T) : 0<gram U i j := positive hm ht hp hw (by omega) i.property.1 j.property.1
  have hn (i : Icc (0:ℝ) T) : U i≠0 := by intro h; have P:=p i i; simp [gram,h] at P
  have c0 : 0≤c := by
    apply le_min <;> rw [pair_formula] <;> exact div_nonneg (p _ _).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmin (i : Icc (0:ℝ) T) : c≤pair U o i := endpoint_minimum U hn p
    (fun i _ _ => order hm ht hp hw dim i.property.1) l o u (fun i=>i.property.1) (fun i=>i.property.2) i
  have attained : ∃i, c=pair U o i := by
    rcases le_total (pair U o l) (pair U o u) with h|h
    · exact ⟨l,min_eq_left h⟩
    · exact ⟨u,min_eq_right h⟩
  constructor
  · obtain ⟨i,hi⟩:=attained
    exact ⟨unit (U i),subset_closure (ConeBudget.PositiveSpan.gen ⟨i,rfl⟩),unit_norm (hn i),hi⟩
  · rintro a ⟨w,hw',hn',rfl⟩
    have H:=ConeBudget.closed_span_angle c0 (unit (U o)) (S:=range (fun i=>unit (U i))) (by
      rintro _ ⟨i,rfl⟩;simpa only [unit_norm (hn i),mul_one] using hmin i) w hw'
    simpa only [hn',mul_one] using H

end EndpointAngle