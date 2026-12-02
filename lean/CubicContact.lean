import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

open Set Filter Topology
noncomputable section
namespace CubicContact

def poly (a b c y : ℝ) := a*y+b*y^2+c*y^3

theorem slope {a b c L U s : ℝ} (hs : s∈Ioo L U)
    (hm : ∀y∈Icc L U,poly a b c s≤poly a b c y) :
    a+2*b*s+3*c*s^2=0 := by
  have m : IsMinOn (poly a b c) (Icc L U) s := isMinOn_iff.mpr hm
  have e := (m.isLocalMin (Icc_mem_nhds hs.1 hs.2)).deriv_eq_zero
  have der : HasDerivAt (poly a b c) (a+2*b*s+3*c*s^2) s := by
    convert (((hasDerivAt_id s).const_mul a).add ((hasDerivAt_pow 2 s).const_mul b)).add
      ((hasDerivAt_pow 3 s).const_mul c) using 1
    simp [poly]
    ring
  exact der.deriv.symm.trans e

theorem factor {a b c s : ℝ} (d : a+2*b*s+3*c*s^2=0) (y : ℝ) :
    poly a b c y-poly a b c s=(y-s)^2*(b+c*(y+2*s)) := by
  unfold poly
  linear_combination (y-s)*d

/-- The minimum set of a nonconstant cubic on an interval is contained
in two sites, at least one of which is an endpoint. A singleton is allowed. -/
theorem sites {a b c L U : ℝ} (lu : L<U) (non : a≠0 ∨ b≠0 ∨ c≠0) :
    ∃l∈({L,U}:Set ℝ),∃s∈Icc L U, ∀y∈Icc L U,
    (∀z∈Icc L U,poly a b c y≤poly a b c z) → y=l ∨ y=s := by
  classical
  let M := fun y=>∀z∈Icc L U,poly a b c y≤poly a b c z
  by_cases hi : ∃s∈Ioo L U,M s
  · obtain ⟨s,hs,sm⟩ := hi
    have sc : s∈Icc L U := ⟨hs.1.le,hs.2.le⟩
    have d := slope hs sm
    have zero (y : ℝ) (hy : y∈Icc L U) (ym : M y) (ys : y≠s) : b+c*(y+2*s)=0 := by
      have eq := le_antisymm (ym s sc) (sm y hy)
      have f := factor d y
      rw [eq,sub_self] at f
      exact (mul_eq_zero.mp f.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr ys))
    have one (y : ℝ) (hy : y∈Ioo L U) (ym : M y) : y=s := by
      by_contra ys
      have dy := slope hy ym
      have ff := zero y ⟨hy.1.le,hy.2.le⟩ ym ys
      have cc : c*(y-s)^2=0 := by linear_combination dy-d-2*(y-s)*ff
      have c0 := (mul_eq_zero.mp cc).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ys))
      simp only [c0,zero_mul,add_zero] at ff
      simp only [c0,ff,mul_zero,zero_mul,add_zero] at d
      rcases non with n|n|n <;> contradiction
    have excl : ¬(M L ∧ M U) := by
      rintro ⟨lm,um⟩
      have fL := zero L ⟨le_rfl,lu.le⟩ lm hs.1.ne
      have fU := zero U ⟨lu.le,le_rfl⟩ um hs.2.ne'
      have cc : c*(U-L)=0 := by linear_combination fU-fL
      have c0 := (mul_eq_zero.mp cc).resolve_right (sub_ne_zero.mpr lu.ne')
      simp only [c0,zero_mul,add_zero] at fL
      simp only [c0,fL,mul_zero,zero_mul,add_zero] at d
      rcases non with n|n|n <;> contradiction
    by_cases ml : M L
    · refine ⟨L,by simp,s,sc,?_⟩
      intro y hy ym
      by_cases yl : y=L
      · exact Or.inl yl
      · exact Or.inr (one y ⟨lt_of_le_of_ne hy.1 (Ne.symm yl),
          lt_of_le_of_ne hy.2 (fun eu=>excl ⟨ml,eu ▸ ym⟩)⟩ ym)
    · refine ⟨U,by simp,s,sc,?_⟩
      intro y hy ym
      by_cases yu : y=U
      · exact Or.inl yu
      · exact Or.inr (one y ⟨lt_of_le_of_ne hy.1 (fun el=>ml (el ▸ ym)),
          lt_of_le_of_ne hy.2 yu⟩ ym)
  · refine ⟨L,by simp,U,⟨lu.le,le_rfl⟩,?_⟩
    intro y hy ym
    by_contra! h
    exact hi ⟨y,⟨lt_of_le_of_ne hy.1 h.1.symm,lt_of_le_of_ne hy.2 h.2⟩,ym⟩

end CubicContact
#print axioms CubicContact.sites
