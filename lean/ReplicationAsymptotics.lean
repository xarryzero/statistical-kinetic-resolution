import GaussianBudgetPhysical
open Filter
open scoped Topology
noncomputable section
namespace ReplicationAsymptotics
def count (z D : ℝ) := (⌈(z/D)^2⌉₊:ℝ)

theorem rounded (z : ℝ) {D : ℝ} (p : 0<D) :
    z^2 ≤ count z D*D^2 ∧ count z D*D^2 ≤ z^2+D^2 := by
  have a := Nat.le_ceil ((z/D)^2)
  have b := Nat.ceil_lt_add_one (sq_nonneg (z/D))
  have e : (z/D)^2*D^2=z^2 := by field_simp
  exact ⟨e ▸ mul_le_mul_of_nonneg_right a (sq_nonneg D),
    by simpa [count,add_mul,e] using mul_le_mul_of_nonneg_right b.le (sq_nonneg D)⟩

theorem scaled {ι : Type*} {l : Filter ι} (z : ℝ) {D s : ι→ℝ} {g : ℝ}
    (dp : ∀ i,0<D i) (sp : ∀ i,0<s i) (gp : 0<g)
    (small : Tendsto s l (𝓝 0)) (approx : Tendsto (fun i=>D i/s i) l (𝓝 g)) :
    Tendsto (fun i => count z (D i)*(s i)^2) l (𝓝 (z^2/g^2)) := by
  have dlim : Tendsto D l (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (sp _).ne',mul_zero] using approx.mul small
  have rad : Tendsto (fun i=>count z (D i)*(D i)^2) l (𝓝 (z^2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (dlim.pow 2))
      (fun i=>(rounded z (dp i)).1) (fun i=>(rounded z (dp i)).2)
  have ratio := rad.div (approx.pow 2) (pow_ne_zero _ gp.ne')
  apply ratio.congr
  intro i
  field_simp [(dp i).ne',(sp i).ne']; ring

theorem inflation {ι : Type*} {l : Filter ι} {z g j : ℝ} {D J s : ι→ℝ}
    (zp : 0<z) (gp : 0<g) (jp : 0<j) (dp : ∀ i,0<D i) (jj : ∀ i,0<J i)
    (sp : ∀ i,0<s i) (small : Tendsto s l (𝓝 0))
    (hd : Tendsto (fun i=>D i/s i) l (𝓝 g)) (hj : Tendsto (fun i=>J i/s i) l (𝓝 j)) :
    Tendsto (fun i => count z (D i)/count z (J i)) l (𝓝 ((j/g)^2)) := by
  have h := (scaled z dp sp gp small hd).div (scaled z jj sp jp small hj)
    (div_ne_zero (pow_ne_zero _ zp.ne') (pow_ne_zero _ jp.ne'))
  convert h using 1
  · funext i
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ (sp i).ne')]
  · field_simp [zp.ne',gp.ne',jp.ne']; ring
end ReplicationAsymptotics