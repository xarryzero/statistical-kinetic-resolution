import ClusterSlice

/-! Assemble statistical witness coefficients on all centered Laplace channels
from a measured linear form. Construct the escape form from a physical subgrid. -/
open Finset Set Filter EndpointAnchored EndpointWitness ClusterObservedNorm ClusterJets
open scoped BigOperators Topology
noncomputable section
namespace ClusterStaticDesign

def weights {n : ℕ} (L : (Fin n→ℝ)→L[ℝ] ℝ) (i : Fin n) := L (Pi.single i 1)

def pack {n : ℕ} (L : (Fin n→ℝ)→L[ℝ] ℝ) : Fin (n+1)→ℝ :=
  Fin.cons (-(∑i,weights L i)) (weights L)

theorem evaluate {n : ℕ} (L : (Fin n→ℝ)→L[ℝ] ℝ) (v : Fin n→ℝ) : ∑i,weights L i*v i = L v := by
  classical
  have h : (∑i,v i • (Pi.single i 1 : Fin n→ℝ))=v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have E := congrArg L h
  simpa only [map_sum,map_smul,smul_eq_mul,weights,mul_comm] using E

theorem packedPair {n : ℕ} (L : (Fin n→ℝ)→L[ℝ] ℝ) (v : Fin n→ℝ) : pairing (pack L) (extend v)=L v := by
  simpa [pairing,extend,pack,Fin.sum_univ_succ] using evaluate L v

theorem packedCurve {n : ℕ} (t : Fin n→ℝ) (L : (Fin n→ℝ)→L[ℝ] ℝ) (y : ℝ) :
    expJet (extend (fun i=>-t i)) (pack L) 0 y = L (ClusterSlice.response t (Real.exp (-y))) := by
  simp only [expJet,pow_zero,one_mul,Fin.sum_univ_succ,extend,pack,Fin.cons_zero,Fin.cons_succ,
    zero_mul,Real.exp_zero,mul_one]
  rw [←evaluate]
  simp only [ClusterSlice.response,ClusterSlice.power,Pi.sub_apply,←Real.exp_mul,mul_sub,mul_one,sum_sub_distrib]
  simp only [neg_mul,mul_neg,mul_comm y]
  ring

theorem packedZero {n : ℕ} (t : Fin n→ℝ) (L : (Fin n→ℝ)→L[ℝ] ℝ) :
    expJet (extend (fun i=>-t i)) (pack L) 0 0=0 := by
  rw [packedCurve]
  rw [neg_zero,Real.exp_zero]
  have one : ClusterSlice.power t 1=(fun _=>1) := funext (fun i=>by simp [ClusterSlice.power])
  simp [ClusterSlice.response,one]

theorem packedJet {n : ℕ} (t : Fin n→ℝ) (L : (Fin n→ℝ)→L[ℝ] ℝ) {j : ℕ} (jp : 0<j) :
    expJet (extend (fun i=>-t i)) (pack L) j 0/j.factorial = (-1:ℝ)^j*L (ClusterSlice.jet t j) := by
  have nz : (j.factorial:ℝ)≠0 := by positivity
  simp only [expJet,Fin.sum_univ_succ,extend,pack,Fin.cons_zero,Fin.cons_succ,zero_pow jp.ne',
    zero_mul,mul_zero,Real.exp_zero,mul_one,zero_add]
  rw [←evaluate,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [←neg_one_mul (t i),mul_pow]
  simp only [ClusterSlice.jet,a]
  ring

theorem staticEscape {n m : ℕ} (hm : Even (m+1)) (t : Fin n→ℝ) (ht : Function.Injective t)
    (tp : ∀i,0<t i) (hn : m+1≤n) :
    ∃ L : (Fin n→ℝ)→L[ℝ] ℝ, (∀j : Fin m,L (ClusterSlice.jet t (j.val+1))=0) ∧
      L (ClusterSlice.jet t (m+1))=1 ∧ (∀u : ℝ,0≤u→0<L (ClusterSlice.col t m u)) ∧
      (∀u : ℝ,0≤u→u≠1→0<L (ClusterSlice.response t u)) := by
  let I : Fin (m+1)→Fin n := Fin.castLE hn
  have Ii : Function.Injective I := (Fin.castLEEmb hn).injective
  obtain ⟨b,low,top,col,pos⟩ := escape_finite hm (ht.comp Ii) (fun i=>tp (I i))
  let L : (Fin n→ℝ)→L[ℝ] ℝ := ∑i,b i • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) (I i)
  have ev (x : Fin n→ℝ) : L x=∑i,b i*x (I i) := by simp [L,ContinuousLinearMap.sum_apply]
  exact ⟨L,fun i => (ev _).trans (low i),(ev _).trans top,
    fun x hx => (col x hx).trans_eq (ev (ClusterSlice.col t m x)).symm,
    fun x hx hnx => (pos x hx hnx).trans_eq (ev (ClusterSlice.response t x)).symm⟩

theorem physicalMargin {n : ℕ} (t : Fin n→ℝ) (tp : ∀i,0<t i) (L : (Fin n→ℝ)→L[ℝ] ℝ)
    (pos : ∀u : ℝ,0≤u→u≠1→0<L (ClusterSlice.response t u)) (l ρ : ℝ) (rp : 0<ρ) :
    ∃ m : ℝ,0<m ∧ ∀x,l≤x → ρ≤|x| → m≤expJet (extend (fun i=>-t i)) (pack L) 0 x := by
  let S := Set.Icc 0 (Real.exp (-l)) ∩ (Set.Iic (Real.exp (-ρ)) ∪ Set.Ici (Real.exp ρ))
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.union isClosed_Ici)
  have S0 : (0:ℝ)∈S := ⟨⟨le_rfl,(Real.exp_pos _).le⟩,Or.inl (Real.exp_pos _).le⟩
  have cont : Continuous (fun u=>L (ClusterSlice.response t u)) := L.continuous.comp
    ((continuous_pi (fun i=>(Real.continuous_rpow_const (tp i).le))).sub continuous_const)
  obtain ⟨v,hv,mn⟩ := compact.exists_isMinOn ⟨_,S0⟩ cont.continuousOn
  have v1 : v≠1 := by
    intro eq
    rw [eq] at hv
    rcases hv.2 with h|h
    · exact (not_le_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr rp))) h
    · exact (not_le_of_gt (Real.one_lt_exp_iff.mpr rp)) h
  refine ⟨_,pos _ hv.1.1 v1,?_⟩
  intro x lx xr
  rw [packedCurve]
  apply mn
  refine ⟨⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg lx)⟩,?_⟩
  rcases le_abs.mp xr with h|h
  · exact Or.inl (Real.exp_le_exp.mpr (neg_le_neg h))
  · exact Or.inr (Real.exp_le_exp.mpr h)

def embedGrid {M n : ℕ} (hn : M≤n) : Fin (M+1)→Fin (n+1) := Fin.cons (0 : Fin (n+1)) (fun j : Fin M=>(Fin.castLE hn j).succ)

theorem subgridInjective {M n : ℕ} (hn : M≤n) (t : Fin n→ℝ) (ti : Function.Injective t)
    (tp : ∀j,0<t j) : Function.Injective (fun j=>extend (fun i=>-t i) (embedGrid hn j)) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [embedGrid,extend,(tp _).ne']
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [embedGrid,extend,(tp _).ne']
    | succ j =>
      simp only [embedGrid,extend,Fin.cons_succ,neg_inj,Fin.succ_inj]
      exact fun eq => (Fin.castLEEmb hn).injective (ti eq)

end ClusterStaticDesign