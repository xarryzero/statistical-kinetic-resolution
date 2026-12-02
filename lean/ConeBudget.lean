import BudgetDistortion
import Mathlib.Analysis.InnerProductSpace.Continuous

open scoped InnerProductSpace
namespace ConeBudget
noncomputable section
open BudgetDistortion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (G : E →ₗ[ℝ] E) (x y : E) := ⟪x,G y⟫_ℝ
def energy (G : E →ₗ[ℝ] E) (x : E) := form G x x

structure MetricBounds (G : E →ₗ[ℝ] E) (m M : ℝ) : Prop where
  symm : ∀ x y, form G x y = form G y x
  bounds : ∀ z, m*⟪z,z⟫_ℝ ≤ energy G z ∧ energy G z ≤ M*⟪z,z⟫_ℝ

theorem energy_span (G : E →ₗ[ℝ] E) {m M : ℝ} (hb : MetricBounds G m M)
    (u v : E) (x y : ℝ) :
    energy G (x • u+y • v) = plane (energy G u) (form G u v) (energy G v) x y := by
  have hs := hb.symm v u
  dsimp [energy,form,plane] at *
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [hs]; ring

theorem restrict_plane (G : E →ₗ[ℝ] E) {m M : ℝ} (hb : MetricBounds G m M)
    {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) {p q : ℝ}
    (hp : p^2=energy G u) (hq : q^2=energy G v) :
    Sandwich m M ⟪u,v⟫_ℝ p q (form G u v) := by
  intro x y
  have R := hb.bounds (x • u+y • v)
  have he : ⟪x • u+y • v,x • u+y • v⟫_ℝ=plane 1 ⟪u,v⟫_ℝ 1 x y := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,real_inner_comm v u]; unfold plane; ring
  rwa [he,energy_span G hb u v x y,←hp,←hq] at R

theorem ratio_rewrite (G : E →ₗ[ℝ] E) {m M : ℝ} (hb : MetricBounds G m M)
    (u w : E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp2 : p^2=energy G u) (hq2 : q^2=energy G w) (r : ℝ) :
    energy G (u+r • w)/energy G u = rayCost (r*q/p) (form G u w/(p*q)) := by
  have H := energy_span G hb u w 1 r
  rw [one_smul,←hp2,←hq2] at H
  rw [H,←hp2]
  unfold plane rayCost
  field_simp [hp.ne', hq.ne']; ring

/-- A bound simultaneous over every remote direction and every admissible
operator, including positive combinations when S contains all cone directions. -/
theorem uniform_floor {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c)
    {G : E →ₗ[ℝ] E} (hb : MetricBounds G m M) {u w : E}
    (hu : ‖u‖=1) (hw : ‖w‖=1) (hcos : c≤⟪u,w⟫_ℝ) {r : ℝ} (hr : 0≤r) :
    worstSq m M c ≤ energy G (u+r • w)/energy G u := by
  have posE : ∀ x : E, ‖x‖=1 → 0<energy G x := by
    intro x hx
    have h0 := (hb.bounds x).1
    rw [real_inner_self_eq_norm_sq,hx] at h0
    linarith
  let p := Real.sqrt (energy G u)
  let q := Real.sqrt (energy G w)
  have hp : 0<p := Real.sqrt_pos.2 (posE u hu)
  have hq : 0<q := Real.sqrt_pos.2 (posE w hw)
  have hp2 : p^2=energy G u := Real.sq_sqrt (posE u hu).le
  have hq2 : q^2=energy G w := Real.sq_sqrt (posE w hw).le
  have h1 : ⟪u,w⟫_ℝ ≤ 1 := by simpa [hu,hw] using real_inner_le_norm u w
  rw [ratio_rewrite G hb u w hp hq hp2 hq2]
  exact budget_floor hm hM hc hcos h1 hp hq (div_nonneg (mul_nonneg hr hq.le) hp.le)
    (restrict_plane G hb hu hw hp2 hq2)

/-- Stretch a single axis while using a common scale on its orthogonal complement. -/
def stretch (m a : ℝ) (e : E) : E →ₗ[ℝ] E where
  toFun x := m • x + (a*⟪e,x⟫_ℝ) • e
  map_add' x y := by simp [inner_add_right,mul_add,add_smul,smul_add]; abel
  map_smul' t x := by simp [real_inner_smul_right,smul_smul,smul_add]; module

theorem stretch_cross (m a : ℝ) (e x y : E) :
    form (stretch m a e) x y = m*⟪x,y⟫_ℝ+a*⟪e,x⟫_ℝ*⟪e,y⟫_ℝ := by
  dsimp [form,stretch]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm x e]
  ring

theorem stretch_admissible {m M a : ℝ} {e : E} (ha : 0≤a)
    (hscale : a*‖e‖^2≤M-m) : MetricBounds (stretch m a e) m M := by
  constructor
  · intro x y; rw [stretch_cross,stretch_cross,real_inner_comm y x]; ring
  · intro z
    unfold energy
    rw [stretch_cross,real_inner_self_eq_norm_sq]
    have habs := abs_real_inner_le_norm e z
    have hs : ⟪e,z⟫_ℝ^2 ≤ ‖e‖^2*‖z‖^2 := by
      calc
        _ ≤ (‖e‖*‖z‖)^2 := (sq_le_sq).2 (by simpa [abs_of_nonneg (mul_nonneg (norm_nonneg e) (norm_nonneg z))] using habs)
        _ = _ := by ring
    constructor
    · nlinarith [mul_nonneg ha (sq_nonneg ⟪e,z⟫_ℝ)]
    · nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_right hscale (sq_nonneg ‖z‖)]

theorem stretch_pair {m M : ℝ} (hM : m≤M) {u w : E}
    (hu : ‖u‖=1) (hw : ‖w‖=1) {c : ℝ} (hc : ⟪u,w⟫_ℝ=c) (hc1 : c<1) :
    let G := stretch m ((M-m)/(2*(1-c))) (u-w)
    let a := (plusPart m c+minusPart M c)/2
    let d := (plusPart m c-minusPart M c)/2
    MetricBounds G m M ∧ energy G u=a ∧ energy G w=a ∧ form G u w=d := by
  dsimp only
  have hwu : ⟪w,u⟫_ℝ=c := (real_inner_comm _ _).trans hc
  have he : ⟪u-w,u⟫_ℝ=1-c := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hu,hwu]; ring
  have hf : ⟪u-w,w⟫_ℝ=c-1 := by rw [inner_sub_left,hc,real_inner_self_eq_norm_sq,hw]; ring
  have hn : ‖u-w‖^2=2*(1-c) := by rw [←real_inner_self_eq_norm_sq,inner_sub_right,he,hf]; ring
  have hd : 0 < 2*(1-c) := by linarith
  refine ⟨stretch_admissible (div_nonneg (sub_nonneg.mpr hM) hd.le) (by rw [hn,div_mul_cancel₀ _ hd.ne']), ?_, ?_, ?_⟩
  · rw [energy,stretch_cross,he,real_inner_self_eq_norm_sq,hu]; dsimp [plusPart,minusPart]
    field_simp [hd.ne',ne_of_gt (sub_pos.mpr hc1)]; ring
  · rw [energy,stretch_cross,hf,real_inner_self_eq_norm_sq,hw]; dsimp [plusPart,minusPart]
    field_simp [hd.ne',ne_of_gt (sub_pos.mpr hc1)]; ring
  · rw [stretch_cross,he,hf,hc]; dsimp [plusPart,minusPart]
    field_simp [hd.ne',ne_of_gt (sub_pos.mpr hc1)]; ring

/-- Squared, normalized residuals for all admissible metrics, all normalized
directions in S, and all nonnegative ray lengths in the original coordinates. -/
def possible (m M : ℝ) (u : E) (S : Set E) : Set ℝ :=
  {b | ∃ G : E →ₗ[ℝ] E, MetricBounds G m M ∧ ∃ w∈S, ∃ r : ℝ, 0≤r ∧
           b = energy G (u+r • w)/energy G u}

theorem sharp_cone {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c)
    (u : E) (hu : ‖u‖=1) (S : Set E) (hunit : ∀ w∈S, ‖w‖=1)
    (hmin : ∀ w∈S, c≤⟪u,w⟫_ℝ) (hatt : ∃ w∈S, ⟪u,w⟫_ℝ=c) :
    IsLeast (possible m M u S) (worstSq m M c) := by
  constructor
  · obtain ⟨w,hw,hcos⟩ := hatt
    have h1 : c ≤ 1 := by simpa [hcos,hu,hunit w hw] using real_inner_le_norm u w
    rcases lt_or_eq_of_le h1 with hc1|rfl
    · let G := stretch m ((M-m)/(2*(1-c))) (u-w)
      let a := (plusPart m c+minusPart M c)/2
      let d := (plusPart m c-minusPart M c)/2
      obtain ⟨hb,eu,ew,cross⟩ := stretch_pair hM hu (hunit w hw) hcos hc1
      change MetricBounds G m M at hb
      change energy G u = a at eu
      change energy G w = a at ew
      change form G u w = d at cross
      have ha : 0<a := by
        exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hm (by linarith))
          (mul_nonneg (hm.le.trans hM) (sub_nonneg.mpr hc1.le))) (by norm_num)
      obtain ⟨s,hs,he⟩ := (ray_minimum (warped m M c)).1
      refine ⟨G,hb,w,hw,s,hs,?_⟩
      have hp := energy_span G hb u w 1 s
      rw [one_smul,eu,ew,cross] at hp
      change 1-(min (warped m M c) 0)^2 = _
      rw [he,hp,eu,←(extremal_plane hm hM hc hc1.le).2]
      change rayCost s (d/a) = plane a d a 1 s/a
      unfold rayCost plane
      field_simp [ha.ne']; ring
    · have hgt : 0<energy (stretch m 0 (0:E)) u := by
        rw [energy,stretch_cross,real_inner_self_eq_norm_sq,hu]; linarith
      have hb : MetricBounds (stretch m 0 (0:E)) m M := stretch_admissible (by norm_num) (by simp [hM])
      refine ⟨_,hb,w,hw,0,le_rfl,?_⟩
      rw [(threshold hm hM (by norm_num) le_rfl).2 (by linarith),zero_smul,add_zero,div_self hgt.ne']
  · rintro _ ⟨G,hb,w,hw,r,hr,rfl⟩
    exact uniform_floor hm hM hc hb hu (hunit w hw) (hmin w hw) hr

/-- Finite nonnegative linear combinations, with the zero sum included. -/
inductive PositiveSpan (S : Set E) : E → Prop
  | zero : PositiveSpan S 0
  | gen {x : E} : x ∈ S → PositiveSpan S x
  | add {x y : E} : PositiveSpan S x → PositiveSpan S y → PositiveSpan S (x+y)
  | scale {x : E} (a : ℝ) : 0≤a → PositiveSpan S x → PositiveSpan S (a • x)

theorem closed_span_angle {c : ℝ} (hc : 0≤c) (u : E) {S : Set E}
    (hS : ∀ w∈S, c*‖w‖ ≤ ⟪u,w⟫_ℝ) :
    ∀ x ∈ closure {w | PositiveSpan S w}, c*‖x‖ ≤ ⟪u,x⟫_ℝ := by
  have hclosed : IsClosed {x : E | c*‖x‖≤⟪u,x⟫_ℝ} :=
    isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)
  apply closure_minimal _ hclosed
  intro x hx
  change PositiveSpan S x at hx
  change c*‖x‖≤⟪u,x⟫_ℝ
  induction hx with
  | zero => simp
  | gen h => exact hS _ h
  | add hx hy ihx ihy =>
      rw [inner_add_right]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc).trans
        (by rw [mul_add]; exact add_le_add ihx ihy)
  | scale a ha hx ih =>
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left ih ha]

/-- Directional generators realize the worst budget on their full closed convex
positive span, including arbitrary conic sums and their limits. -/
theorem sharp_closed_cone {m M c : ℝ} (hm : 0<m) (hM : m≤M) (hc : 0≤c)
    (u : E) (hu : ‖u‖=1) (S : Set E)
    (hmin : ∀ w∈S, c*‖w‖≤⟪u,w⟫_ℝ)
    (hatt : ∃ w∈S, ‖w‖=1 ∧ ⟪u,w⟫_ℝ=c) :
    IsLeast (possible m M u {w | w∈closure {x | PositiveSpan S x} ∧ ‖w‖=1}) (worstSq m M c) := by
  apply sharp_cone hm hM hc u hu _ (fun _ h => h.2)
  · intro w hw
    have h := closed_span_angle hc u hmin w hw.1
    simpa [hw.2] using h
  · obtain ⟨w,hw,hu',he⟩ := hatt
    exact ⟨w,⟨subset_closure (PositiveSpan.gen hw),hu'⟩,he⟩

end
end ConeBudget
