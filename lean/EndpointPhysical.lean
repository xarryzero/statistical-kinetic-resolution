import EndpointSubgrid
import EndpointAperture
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators InnerProductSpace Topology
open EndpointProjection EndpointSubgrid EndpointAperture
noncomputable section
namespace EndpointPhysical
variable {N : Type*} [Fintype N]

def vec (x : N → ℝ) : EuclideanSpace ℝ N := (WithLp.equiv 2 _).symm x

def ray (m : ℕ) (t sc : N → ℝ) (u : ℝ) : EuclideanSpace ℝ N :=
  vec (fun i => residual (lower m t sc) (remote m t sc (fun _ : Fin 1 => u)) i 0)

theorem eqcolumn (m : ℕ) (t sc : N → ℝ) {p : ℕ} (u : Fin p → ℝ) (j : Fin p) (i : N) :
    residual (lower m t sc) (remote m t sc u) i j=ray m t sc (u j) i := by
  rfl

theorem kernel {m p : ℕ} (t sc : N → ℝ) (x y : Fin p → ℝ) :
    (residual (lower m t sc) (remote m t sc x)).transpose * residual (lower m t sc) (remote m t sc y) =
      fun i j => gram (ray m t sc) (x i) (y j) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,eqcolumn,gram,PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro k _
  exact mul_comm _ _

theorem strict_gram {m p : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i)
    {x y : Fin p → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hxn : ∀ i,0≤x i) (hyn : ∀ i,0≤y i)
    (dim : m+p ≤ Fintype.card N) :
    0 < Matrix.det (fun i j => gram (ray m t sc) (x i) (y j)) := by
  simpa only [kernel] using projected_tp hm ht hp hw hx hy hxn hyn dim

theorem ray_pos {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+1≤Fintype.card N)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0<gram (ray m t sc) x y := by
  have H := strict_gram (p:=1) hm ht hp hw (x:=fun _ => x) (y:=fun _ => y)
    (fun i j h => ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h)).elim)
    (fun i j h => ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h)).elim) (fun _ => hx) (fun _ => hy) dim
  simpa [Matrix.det_fin_one] using H

theorem two_order {x y : ℝ} (h : x<y) : StrictMono (![x,y] : Fin 2 → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i; fin_cases i; exact h

theorem two_nonneg {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (i : Fin 2) : 0≤(![x,y] : Fin 2 → ℝ) i := by
  fin_cases i; exact hx; exact hy

theorem ray_order {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N)
    {x y z : ℝ} (hx : 0≤x) (hxy : x<y) (hyz : y<z) :
    gram (ray m t sc) x z * gram (ray m t sc) y y <
    gram (ray m t sc) x y * gram (ray m t sc) y z := by
  have H := strict_gram hm ht hp hw (two_order hxy) (two_order hyz) (two_nonneg hx (hx.trans hxy.le))
    (two_nonneg (hx.trans hxy.le) (hx.trans (hxy.trans hyz).le)) dim
  simpa [Matrix.det_fin_two,sub_pos] using H

def site (m : ℕ) (t sc : N → ℝ) (T : ℝ) (u : Set.Icc (0:ℝ) T) := ray m t sc u
def left (T : ℝ) (hT : 1≤T) : Set.Icc (0:ℝ) T := ⟨0,le_rfl,by linarith⟩
def centre (T : ℝ) (hT : 1≤T) : Set.Icc (0:ℝ) T := ⟨1,zero_le_one,hT⟩
def right (T : ℝ) (hT : 1≤T) : Set.Icc (0:ℝ) T := ⟨T,by linarith,le_rfl⟩

theorem physical_sharp {m : ℕ} (hm : Even (m+1)) {t sc : N → ℝ}
    (ht : Function.Injective t) (hp : ∀ i,0<t i) (hw : ∀ i,0<sc i) (dim : m+2≤Fintype.card N)
    {T l L : ℝ} (hT : 1≤T) (hl : 0<l) (hL : l≤L) :
    let U := site m t sc T
    let o := centre T hT
    let S := Set.range (fun i => unit (U i))
    let C := min (pair U o (left T hT)) (pair U o (right T hT))
    IsLeast (ConeBudget.possible l L (unit (U o)) {w | w ∈ closure {x | ConeBudget.PositiveSpan S x} ∧ ‖w‖=1})
      (BudgetDistortion.worstSq l L C) := by
  let U := site m t sc T
  have pos (i j : Set.Icc (0:ℝ) T) : 0< gram U i j := ray_pos hm ht hp hw (by omega) i.property.1 j.property.1
  have hn (i : Set.Icc (0:ℝ) T) : U i≠0 := by
    intro e; have P := pos i i; rw [gram,e,inner_zero_left] at P; exact (lt_irrefl _ P)
  exact sharp_budget U hn pos (fun i _ _ => ray_order hm ht hp hw dim i.property.1)
    _ _ _ (fun i => i.property.1) (fun i => i.property.2) hl hL
end EndpointPhysical