import EndpointWitness
import ClusterSharpDistance

/-! A genuine compact hyperplane slice for the finite Laplace escape directions.
The survival coordinate u=exp(-offset) includes the infinite-rate endpoint u=0
and the confluence point u=1. The quotient cancels only the lower true jets. -/
open Finset Set Filter EndpointAnchored EndpointCompact EndpointWitness
open scoped Topology BigOperators
noncomputable section
namespace ClusterSlice

def power {n : ℕ} (t : Fin n→ℝ) (u : ℝ) : Fin n→ℝ := fun i=>u^(t i)
def response {n : ℕ} (t : Fin n→ℝ) (u : ℝ) := power t u - fun _=>1
def jet {n : ℕ} (t : Fin n→ℝ) (j : ℕ) : Fin n→ℝ := fun i=>a (t i) j
def col {n : ℕ} (t : Fin n→ℝ) (m : ℕ) (u : ℝ) : Fin n→ℝ := fun i=>column m (t i) u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalized {n : ℕ} (t : Fin n→ℝ) (m : ℕ) (P : (Fin n→ℝ) →L[ℝ] F)
    (e : F→L[ℝ] ℝ) (u : ℝ) := (e (P (col t m u)))⁻¹ • P (col t m u)

def slice {n : ℕ} (t : Fin n→ℝ) (m : ℕ) (P : (Fin n→ℝ) →L[ℝ] F)
    (e : F→L[ℝ] ℝ) (l : ℝ) := normalized t m P e '' Icc 0 (Real.exp (-l))

theorem compactSlice {n : ℕ} (t : Fin n→ℝ) (hp : ∀i,0<t i) (m : ℕ)
    (P : (Fin n→ℝ) →L[ℝ] F) (e : F→L[ℝ] ℝ) (l : ℝ)
    (pos : ∀u∈Icc 0 (Real.exp (-l)), 0<e (P (col t m u))) :
    IsCompact (slice t m P e l) ∧ (slice t m P e l).Nonempty ∧
    (∀x∈slice t m P e l,e x=1) := by
  have cont : Continuous (col t m) := continuous_pi (fun i =>
    (continuous_entry (hp i).le (m+1)).sub (continuous_entry (by norm_num : (0:ℝ)≤0) (m+1)))
  have pcont := P.continuous.comp cont
  refine ⟨isCompact_Icc.image_of_continuousOn (((e.continuous.comp pcont).continuousOn.inv₀
    (fun u hu=>(pos u hu).ne')).smul pcont.continuousOn),
    ⟨_,0,⟨le_rfl,(Real.exp_pos _).le⟩,rfl⟩,?_⟩
  rintro x ⟨u,hu,rfl⟩
  simp [normalized,(pos u hu).ne']

theorem center {n : ℕ} (t : Fin n→ℝ) (m : ℕ) (P : (Fin n→ℝ) →L[ℝ] F) (e : F→L[ℝ] ℝ) :
    normalized t m P e 1=(e (P (jet t (m+1))))⁻¹ • P (jet t (m+1)) := by
  have h : col t m 1=jet t (m+1) := funext (fun _=>centre_column ..)
  rw [normalized,h]

/-- The raw lower-jet polynomial vanishes exactly after projection. The compact
column is a positive rescaling of the projected true physical response off-centre. -/
theorem projectedColumn {n m : ℕ} (hm : Even (m+1)) (t : Fin n→ℝ)
    (P : (Fin n→ℝ) →L[ℝ] F) (low : ∀j : Fin m,P (jet t (j.val+1))=0)
    {u : ℝ} (hu : 0≤u) (hne : u≠1) :
    ∃ α : ℝ,0<α ∧ P (col t m u)=α • P (response t u) := by
  by_cases hz : u=0
  · subst u; refine ⟨1,zero_lt_one,?_⟩; rw [one_smul]
    congr 1; funext i; simp [col,column,response,power,entry,cut_vanish (by norm_num : (0:ℝ)≤1/2)]
  have up : 0<u := lt_of_le_of_ne hu (Ne.symm hz)
  let x := Real.log u
  have xn : x≠0 := fun h => hne (Real.log_injOn_pos up (by norm_num : (1:ℝ)∈Set.Ioi 0) (h.trans Real.log_one.symm))
  let L : Fin n→ℝ := fun i=>lift (t i) (m+1) x
  have ident : response t u = (∑j : Fin m, x^(j.val+1) • jet t (j.val+1)) + x^(m+1) • L := by
    funext i
    simp only [response,power,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jet,L]
    rw [Real.rpow_def_of_pos up]
    change Real.exp (x*t i)-1=_
    rw [mul_comm x,exact_lift _ xn]
    have po : poly (t i) (m+1) x=1+∑j : Fin m, a (t i) (j.val+1)*x^(j.val+1) := by
      rw [poly,sum_range_succ',←Fin.sum_univ_eq_sum_range]
      simp [a,add_comm]
    rw [po]
    simp only [mul_comm (x^_) (a _ _)]
    ring
  have hR : P (response t u)=x^(m+1) • P L := by
    rw [ident,map_add,map_sum,map_smul]
    simp [map_smul,low]
  have colid : col t m u=cut u • L + (1-cut u) • response t u := by
    funext i
    simp [col,column,entry,zero_frequency,response,power,L,x]
    ring
  have ap : 0 < cut u/(x^(m+1))+(1-cut u) := by
    by_cases h : cut u=0
    · simp [h]
    · exact add_pos_of_pos_of_nonneg (div_pos (lt_of_le_of_ne (cut_nonneg _) (Ne.symm h)) (hm.pow_pos xn)) (sub_nonneg.mpr (cut_le _))
  refine ⟨_,ap,?_⟩
  rw [colid,map_add,map_smul,map_smul,hR]
  simp only [smul_smul,←add_smul]
  congr 1; field_simp [xn]

theorem normalizedPhysical {n m : ℕ} (hm : Even (m+1)) (t : Fin n→ℝ)
    (P : (Fin n→ℝ) →L[ℝ] F) (e : F→L[ℝ] ℝ) (low : ∀j : Fin m,P (jet t (j.val+1))=0)
    {u : ℝ} (hu : 0≤u) (hne : u≠1) (p : 0<e (P (col t m u))) :
    ∃ α : ℝ,0<α ∧ normalized t m P e u=α • P (response t u) := by
  obtain ⟨b,bp,eq⟩ := projectedColumn hm t P low hu hne
  refine ⟨_,mul_pos (inv_pos.mpr p) bp,?_⟩
  change (e (P (col t m u)))⁻¹ • P (col t m u)=_
  nth_rw 2 [eq]
  rw [smul_smul]

/-- Approximate a compactified rate by a physical rate, simultaneously on all
finitely many strictly positive observation times. -/
theorem finiteApprox {n : ℕ} (t : Fin n→ℝ) (ht : ∀i,0<t i) (l : ℝ) {u : ℝ}
    (hu : u∈Icc 0 (Real.exp (-l))) (H : ℝ) (hp : 0<H) :
    ∃ y : ℝ,l≤y ∧ ∀i,|Real.exp ((-t i)*y)-power t u i|≤H := by
  by_cases hz : u=0
  · subst u

    have ev (i : Fin n) : ∀ᶠ y : ℝ in atTop, Real.exp ((-t i)*y)≤H := by
      have hlim : Tendsto (fun y : ℝ => Real.exp ((-t i)*y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (ht i)))
      have lt : ∀ᶠ y : ℝ in atTop, Real.exp ((-t i)*y)<H := hlim (Iio_mem_nhds hp)
      exact lt.mono (fun _ h=>h.le)
    have all := (Filter.eventually_all).2 ev
    obtain ⟨y,hy,good⟩ := ((eventually_ge_atTop l).and all).exists
    refine ⟨y,hy,fun i=>?_⟩
    simpa [power,Real.zero_rpow (ht i).ne',abs_of_pos (Real.exp_pos _)] using good i
  · have up := lt_of_le_of_ne hu.1 (Ne.symm hz)
    refine ⟨-Real.log u,?_,?_⟩
    · have h := Real.log_le_log up hu.2
      rw [Real.log_exp] at h; linarith
    · intro i
      simp [power,Real.rpow_def_of_pos up,mul_comm,abs_of_nonneg hp.le,hp.le]

end ClusterSlice