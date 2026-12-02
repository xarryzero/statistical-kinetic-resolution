import ClusterAtomic

/-! Exact lower-bound identities for a prescribed mass and its explicit monic
polynomial, in the cardinal basis for distinct positive-weight reference sites. -/
open Finset Polynomial ClusterGram ClusterCardinal
open scoped BigOperators
noncomputable section
namespace ClusterCertificate

def kernel {r : ℕ} (x w : Fin r→ℝ) (z β : ℝ) : ℝ[X] :=
  P x + C (β*signedD x w z) * ∑ i, C (v x w z i) * basisLower x w i

theorem nodalDerivative {r : ℕ} (x : Fin r→ℝ) (i : Fin r) :
    (P x).derivative.eval (x i)=slope x i := by
  classical
  have eqn : P x=(X-C (x i))*R x i := by
    symm
    exact univ.mul_prod_erase (fun j : Fin r => X-C (x j) : Fin r → ℝ[X]) (mem_univ i)
  simp [eqn,derivative_mul,R,factors,ClusterCardinal.slope,Polynomial.eval_prod]

theorem signedScale {r} (x w : Fin r→ℝ) (z : ℝ)
    (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i) (i : Fin r) :
    signedD x w z/(Real.sqrt (w i)*(P x).derivative.eval (x i))=(z-x i)*v x w z i := by
  rw [nodalDerivative]
  unfold signedD v cardinalAt
  field_simp [sub_ne_zero.mpr (hz i),slope_ne_zero hx i,(Real.sqrt_pos.mpr (hw i)).ne']
  ring

theorem kernelQuery {r} (hr : 0<r) (x w : Fin r→ℝ) (z β : ℝ)
    (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i) :
    (kernel x w z β).eval z=(1+β)*annihilator x z := by
  obtain ⟨_,hE,_,hn⟩ := evalBasis hr x w z hx hz hw
  have hP : (P x).eval z=annihilator x z := by simp [P,factors,Polynomial.eval_prod,annihilator]
  have hsum : Real.sqrt (massScale x w z)*(∑i, v x w z i*(basisLower x w i).eval z)=1 := by
    rw [mul_sum,←hn]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, hE,pow_two]
  simp only [kernel,eval_add,eval_mul,eval_C,eval_finset_sum,hP,signedD]
  rw [show β*(annihilator x z*Real.sqrt (massScale x w z))*
      (∑i,v x w z i*(basisLower x w i).eval z)= β*annihilator x z*
      (Real.sqrt (massScale x w z)*(∑i,v x w z i*(basisLower x w i).eval z)) by ring, hsum]
  ring

theorem kernelReference {r} (x w : Fin r→ℝ) (z β : ℝ)
    (hx : Function.Injective x) (hw : ∀i,0<w i) (i : Fin r) :
    (kernel x w z β).eval (x i)=β*signedD x w z*(v x w z i/Real.sqrt (w i)) := by
  have hp0 : (P x).eval (x i)=0 := by rw [←factorSeparation x i]; simp
  simp only [kernel,eval_add,hp0,zero_add,eval_mul,eval_C,eval_finset_sum]
  congr 1
  have b := fun j => (referenceBasis x w z hx hw j i).1
  simp [b, mul_ite, div_eq_mul_inv]

theorem kernelEnergy {r} (hr : 0<r) (x w : Fin r→ℝ) (z β : ℝ)
    (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i) :
    ∑i,w i*((kernel x w z β).eval (x i))^2=β^2*gapScale x w z := by
  obtain ⟨op,_,_,hn⟩ := evalBasis hr x w z hx hz hw
  have sd : (signedD x w z)^2=gapScale x w z := by
    simp [signedD,gapScale,mul_pow,Real.sq_sqrt (Real.sqrt_pos.mp op).le]
  calc
    _ = ∑i,(β*signedD x w z)^2*(v x w z i)^2 := by
      apply sum_congr rfl
      intro i _
      rw [kernelReference x w z β hx hw i,mul_pow,div_pow,Real.sq_sqrt (hw i).le]
      field_simp [(hw i).ne']
    _ = _ := by rw [←mul_sum,hn,mul_one,mul_pow,sd]

theorem exactWitnessGap {r} (hr : 0<r) (x w : Fin r→ℝ) (z β : ℝ) (hb : 0≤β)
    (hx : Function.Injective x) (hz : ∀i,z≠x i) (hw : ∀i,0<w i) :
    massScale x w z * profile β * ((kernel x w z β).eval z)^2 -
      (∑i,w i*((kernel x w z β).eval (x i))^2) = β*gapScale x w z := by
  rw [kernelEnergy hr x w z β hx hz hw,kernelQuery hr x w z β hx hz hw]
  unfold profile gapScale
  field_simp; ring

end ClusterCertificate