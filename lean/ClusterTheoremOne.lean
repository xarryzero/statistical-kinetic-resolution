import ClusterPhysicalDistance

/-! The paper's literal absolute-rate global distance law. The only inputs are
the physical rate, finite positive distinct times, and invertible whitening. -/
open Set ClusterRateBasis ClusterCardinal
noncomputable section
namespace ClusterTheoremOne

theorem oddsMono {a b : ℝ} (ab : a≤b) (b1 : b<1) : a/(1-a)≤b/(1-b) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem profileOdds {a : ℝ} (a1 : a<1) : profile (a/(1-a))=a := by
  unfold profile
  have h : 1-a≠0 := by linarith
  have id : 1+a/(1-a)=(1-a)⁻¹ := by field_simp [h]
  rw [id,div_inv_eq_mul,div_mul_cancel₀ _ h]

/-- Global Laplace collision distance for arbitrary finite experimental designs,
including near-colliding query and positive moving population weights. -/
theorem exponentialDistance : PhysicalCollision.exponentialDistance := by
  intro r n hr hn t ti tp c cp W
  dsimp only
  let M := 2*r
  let A := offset t c W
  let g := ClusterDesignDistance.gamma M t A (-c)
  have eg := physicalGamma (by omega : 0<2*r) (even_two_mul r) t c W
  rw [eg]
  obtain ⟨gp,law⟩ := ClusterDesignDistance.allDesigns hr t ti tp hn A (-c) (by linarith)
  refine ⟨gp,?_⟩
  intro lo hi loP lh hi1
  have lo1 := lh.trans_lt hi1
  obtain ⟨K,h,Kp,hp,bd⟩ := law (lo/(1-lo)) (hi/(1-hi))
    (div_pos loP (sub_pos.mpr lo1)) (oddsMono lh hi1)
  refine ⟨K,min h c,Kp,lt_min hp cp,?_⟩
  intro H HP Hs x w z lam hx hz hw ws rx rz lb ub
  let β := lam/(1-lam)
  let δ := gapScale x w z*β
  have lam1 := ub.trans_lt hi1
  have bp : 0<β := div_pos (loP.trans_le lb) (sub_pos.mpr lam1)
  have dp : 0<δ := mul_pos (harmonic_positive hr hx hz hw) bp
  have lz : -c≤z := by have := (abs_le.mp rz).1; have := Hs.trans (min_le_right h c); linarith
  have b := bd x w z H β hx hz hw ws rx rz lz HP (Hs.trans (min_le_left ..)) (oddsMono lb lam1) (oddsMono ub hi1)
  rw [profileOdds lam1] at b
  rw [ClusterPhysicalDistance.gap_eq t tp c W x w z lam]
  simp only [add_zero]
  change |_/δ-g|≤K*H at b
  have b' := mul_le_mul_of_nonneg_right b dp.le
  rw [←abs_of_pos dp,←abs_mul] at b'
  rw [abs_of_pos dp,sub_mul,div_mul_cancel₀ _ dp.ne'] at b'
  simpa only [δ,β,g,A,M,abs_of_pos dp,mul_comm,mul_assoc,mul_left_comm] using b'

end ClusterTheoremOne