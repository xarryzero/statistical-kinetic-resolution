import KernelTransfer
import ClusterRecovery
open Finset ClusterGram ClusterCardinal ClusterReadings
open scoped BigOperators
noncomputable section
namespace KernelLocal

def jet {r} (f : ℕ→ℝ→ℝ) (u : Fin (2*r+1)→ℝ) := ∑j : Fin (2*r+1), (f j.val 0/j.val.factorial)*u j

/-- Finite positive recovery with at most r+1 physical sites and arbitrary local C^(2r) readouts. -/
theorem prescribedReadings (r n : ℕ) (hr : 0<r) (lo hi : ℝ)
    (hlo : 0<lo) (hhi : lo≤hi) (f : Fin n→ℕ→ℝ→ℝ)
    (S Z : ℝ) (sp : 0<S) (zp : 0≤Z) (df : ∀k,KernelMoving.chain (2*r) (f k) S)
    (fb : ∀k y,y∈Set.Icc (-S) S → |f k (2*r) y|≤Z) (u : Fin (2*r+1)→ℝ)
    (u0 : u 0=0) (ut : u (Fin.last (2*r))=1) :
    ∃ R K H₀ : ℝ, 1≤R ∧ 0<K ∧ 0<H₀ ∧
    ∀ (x w : Fin r→ℝ) (z H β : ℝ), Function.Injective x →
    (∀i,z≠x i) → (∀i,0<w i) → (∑i,w i)=1 → 0<H → H≤H₀ →
    |z|≤H → (∀i,|x i|≤H) → lo≤β → β≤hi →
    ∃ (v pw : Fin (r+1)→ℝ) (i : Fin (r+1)), Function.Injective v ∧ v i=z ∧
    (∀j,0<pw j) ∧ (∑j,pw j)=1 ∧ (∀j,|v j|≤R*H) ∧
    massScale x w z * profile β ≤ pw i ∧
    ∀ω : ℝ,(∀k s,|s|≤R*H → |f k (2*r) s-f k (2*r) 0|≤ω) → ∀k, |lawEval pw v (f k 0) -
      lawEval w x (f k 0) - gapScale x w z*β*jet (f k) u|
      ≤ K*(gapScale x w z*(H+ω)) := by
  classical
  let B := ∑j,|u j|
  have hpB : 0≤B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hub (j) : |u j|≤B := single_le_sum (fun i _ => abs_nonneg (u i)) (mem_univ j)
  obtain ⟨R,A,h,R1,Ap,hp,gen⟩ :=
    ClusterRecovery.forcedMomentRecovery r hr lo hi B hlo hhi hpB
  choose C b cp bp trans using (fun i : Fin n => KernelTransfer.raw_reading_transfer hr (f i) S Z B sp zp hpB (df i) (fb i))
  let Z := 1 + ∑ i, (b i)⁻¹
  have zn : 0 ≤ ∑i, (b i)⁻¹ := sum_nonneg (fun i _ => (inv_pos.mpr (bp i)).le)
  have zp : 0<Z := by dsimp [Z]; linarith
  have Rpos := zero_lt_one.trans_le R1
  have hpos : 0<1/(R*Z) := by positivity
  have hip := hlo.trans_le hhi
  let fac (i : Fin n) := C i*(hi+1)*R + A*|jet (f i) u|
  have facn (i) : 0≤fac i := by have := cp i; dsimp [fac]; positivity
  let K := 1+∑ i,fac i
  have fn := sum_nonneg (s:=univ) (fun i _ => facn i)
  have kp : 0<K := by dsimp [K]; linarith
  refine ⟨R,K,min h (min (1/(R*Z)) (1/A)),R1,kp,
    lt_min hp (lt_min hpos (one_div_pos.mpr Ap)),?_⟩
  intro x w z H β hx hz hw ws hH hs hzH hxH lb ub
  obtain ⟨v,pw,i,inj,atZ,pn,mass,rad,anchor,mom⟩ :=
    gen x w z H β u hx hz hw ws hH (hs.trans (min_le_left _ _)) hzH hxH lb ub u0 ut hub
  refine ⟨v,pw,i,inj,atZ,pn,mass,rad,anchor,?_⟩
  intro ω modg k
  have ωn : 0≤ω := (abs_nonneg _).trans (modg k 0 (by simpa using (mul_pos (zero_lt_one.trans_le R1) hH).le))
  have bZ : (b k)⁻¹≤Z := (single_le_sum (fun i _ => (inv_pos.mpr (bp i)).le) (mem_univ k)).trans
    (by dsimp only [Z]; linarith)
  have rhb : R*H ≤ b k := by
    have bd := (le_div_iff₀ (mul_pos Rpos zp)).mp
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ib : 1/b k≤ Z := by simpa [one_div] using bZ
    have ibb := (div_le_iff₀ (bp k)).mp ib
    nlinarith only [mul_le_mul_of_nonneg_left ibb (mul_nonneg Rpos.le hH.le),
      mul_le_mul_of_nonneg_right bd (bp k).le]
  have rhp := mul_pos Rpos hH
  have rhle : H≤R*H := by nlinarith only [mul_le_mul_of_nonneg_right R1 hH.le]
  have gs := harmonic_positive hr hx hz hw
  let η := gapScale x w z*(β+A*H)
  have betaP := hlo.trans_le lb
  have ep : 0 ≤ η := by dsimp [η]; positivity
  have sm := (le_div_iff₀ Ap).mp (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have bA : β+A*H ≤ hi+1 := by nlinarith only [sm,ub]
  have er := trans k (R*H) rhp rhb x w hx (fun j => (hxH j).trans rhle)
    (r+1) v pw (fun j => (pn j).le) rad η u ep hub
    (fun j => sub_eq_iff_eq_add.mpr (by simpa only [lawEval,η,add_comm (gapScale x w z*(β+A*H)*u j) _] using mom j)) ω (modg k)
  let J := jet (f k) u
  let E := lawEval pw v (f k 0) - lawEval w x (f k 0)
  change |E-η*J| ≤ C k*(η*(R*H+ω)) at er
  change |E-gapScale x w z*β*J| ≤ K*(gapScale x w z*(H+ω))
  rw [show E-gapScale x w z*β*J=(E-η*J) + (gapScale x w z*H*A)*J by dsimp [η]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg gs.le hH.le) Ap.le)]
  have fk : fac k ≤ K :=
    (single_le_sum (fun j _ => facn j) (mem_univ k)).trans (by dsimp only [K]; linarith)
  apply (add_le_add_right er _).trans
  calc
    _ ≤ fac k*(gapScale x w z*(H+ω)) := by
      dsimp only [η,fac,J]
      have kk:=cp k
      have per := mul_le_mul_of_nonneg_right bA (show 0≤C k*gapScale x w z*(R*H+ω) by positivity)
      have ex:=mul_le_mul_of_nonneg_right R1 (show 0≤C k*(hi+1)*gapScale x w z*ω by positivity)
      nlinarith only [per,ex,mul_nonneg (mul_nonneg (mul_nonneg Ap.le (abs_nonneg (jet (f k) u))) gs.le) ωn]
    _ ≤ _ := mul_le_mul_of_nonneg_right fk (mul_nonneg gs.le (add_nonneg hH.le ωn))

end KernelLocal