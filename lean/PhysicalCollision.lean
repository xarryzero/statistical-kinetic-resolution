import MeasuredCone
import ClusterCardinal
import PhysicalMomentModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Finset Metric MeasureTheory
open scoped BigOperators
noncomputable section
namespace PhysicalCollision
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nuisance (M : ℕ) (J : ℕ → E) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ j : ℕ, 0 < j ∧ j < M ∧ x=J j}
def changes (I : Set ℝ) (f : ℝ → E) (c : ℝ) : Set E := (fun k => f k - f c) '' I
def gamma (M : ℕ) (J : ℕ → E) (I : Set ℝ) (f : ℝ → E) (c : ℝ) :=
  infDist (-(J M)) (MeasuredCone.closedCone ((nuisance M J : Set E) ∪ changes I f c))

def alternatives (I : Set ℝ) (f : ℝ → E) (q a : ℝ) : Set E :=
  {m | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ, k ∈ I) ∧
    a ≤ μ.real {q} ∧ m=∫ k, f k ∂μ}

def finiteGap {r : ℕ} (I : Set ℝ) (f : ℝ → E) (c : ℝ)
    (x w : Fin r → ℝ) (z lam : ℝ) := infDist (∑ i, w i • f (c+x i))
    (alternatives I f (c+z) (lam*ClusterCardinal.massScale x w z))

/-- Quantified distance conclusion. The common constants precede every moving weight,
query, site and fraction. H may be any enclosing radius, including their exact maximum. -/
def uniformGap (r : ℕ) (I : Set ℝ) (f : ℝ → E) (c g : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → hi < 1 → ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
    ∀ H : ℝ, 0 < H → H ≤ H₀ → ∀ x w : Fin r → ℝ, ∀ z lam : ℝ,
    Function.Injective x → (∀ i, z ≠ x i) → (∀ i, 0 < w i) → (∑ i, w i)=1 →
    (∀ i, |x i| ≤ H) → |z| ≤ H → lo ≤ lam → lam ≤ hi →
    |finiteGap I f c x w z lam - (lam/(1-lam))*ClusterCardinal.gapScale x w z*g| ≤
      (lam/(1-lam))*ClusterCardinal.gapScale x w z*C*(H+Ω (C*H))

def expDesign {n : ℕ} (t : Fin n → ℝ) (W : (Fin n → ℝ) →L[ℝ] E) (k : ℝ) :=
  W (fun i => Real.exp (-t i*k))
def expJet {n : ℕ} (t : Fin n → ℝ) (W : (Fin n → ℝ) →L[ℝ] E) (c : ℝ) (j : ℕ) :=
  W (fun i => (-t i)^j*Real.exp (-t i*c)/(Nat.factorial j : ℝ))

/-- Theorem 1 distance claim as an explicit obligation, separate from the support count. -/
def exponentialDistance : Prop :=
  ∀ (r n : ℕ), 0 < r → 2*r ≤ n → ∀ t : Fin n → ℝ, Function.Injective t → (∀ i, 0<t i) →
    ∀ c : ℝ, 0 < c → ∀ W : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    let f := expDesign t W.toContinuousLinearMap
    let J := expJet t W.toContinuousLinearMap c
    let g := gamma (2*r) J (Ici 0) f c
    0 < g ∧ uniformGap r (Ici 0) f c g (fun _ => 0)

/-- Measured support direction and positive primal value on the *actual*
domain of physical generators. Closure includes every finite-data limit. -/
theorem physical_dual [ProperSpace E] (M : ℕ) (J : ℕ → E) (I : Set ℝ) (f : ℝ → E)
    (c : ℝ) (u : E →L[ℝ] ℝ)
    (jets : ∀ j : ℕ, 0 < j → j < M → u (J j) = 0)
    (top : 0 < u (J M)) (escape : ∀ k ∈ I, 0 ≤ u (f k - f c)) :
    0 < gamma M J I f c ∧ ∃ b : E →L[ℝ] ℝ, ‖b‖=1 ∧ b (J M)=gamma M J I f c ∧
      (∀ j : ℕ, 0 < j → j < M → b (J j)=0) ∧ (∀ k ∈ I, 0 ≤ b (f k-f c)) := by
  have hN : nuisance M J ≤ LinearMap.ker (u : E →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,hm,rfl⟩
    exact jets j hj hm
  have hS : ∀ v ∈ changes I f c, 0 ≤ u v := by rintro _ ⟨k,hk,rfl⟩; exact escape k hk
  obtain ⟨_,b,_,hp,_,hn,hv,_,hb,hs,_⟩ := MeasuredCone.measured_duality
    (nuisance M J) (changes I f c) (J M) u (fun x hx => hN hx) hS top
  refine ⟨hp,b,hn,hv,?_,?_⟩
  · intro j hj hM
    exact hb _ (Submodule.subset_span ⟨j,hj,hM,rfl⟩)
  · intro k hk
    exact hs _ ⟨k,hk,rfl⟩
end PhysicalCollision
