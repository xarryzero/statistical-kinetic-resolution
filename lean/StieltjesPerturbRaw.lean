import StieltjesPerturbMatrix
open Finset Set Polynomial Matrix
open scoped BigOperators
namespace StieltjesPerturbRaw
open StieltjesMoments StieltjesPerturbPole StieltjesPerturbMatrix

noncomputable section
def obs {r m} (p : Fin m → ℝ) (x W : Fin r → ℝ) (j : Fin m) :=
  ∑ i,W i*(x i-p j)⁻¹
def tilt {r m} (p : Fin m → ℝ) (x W : Fin r → ℝ) (i : Fin r) :=
  W i/(den p).eval (x i)
def poleWidth {m} (p σ : Fin m → ℝ) (j : Fin m) := |weight p j| * σ j

theorem corner_expr {r m} (p σ : Fin m → ℝ) (x W : Fin r → ℝ) (η : ℝ)
    (hp : Function.Injective p) (hsep : ∀ i j,x i≠p j) (hn : ∑ i,W i=1)
    (f : ℝ[X]) (hf : f.natDegree≤m) :
    corner p (obs p x W) (fun j=>η*σ j) f =
      (∑ i,tilt p x W i*f.eval (x i))+η*∑ j,poleWidth p σ j*f.eval (p j) := by
  have tex (i : Fin r) : tilt p x W i*f.eval (x i) =
      W i*constantPart p f + ∑ j, W i*(weight p j*(x i-p j)⁻¹*f.eval (p j)) := by
    dsimp [tilt]
    rw [show W i/(den p).eval (x i)*f.eval (x i)=W i*(f.eval (x i)/(den p).eval (x i)) by ring,
      pole_expansion p hp f hf (hsep i),mul_add,mul_sum]
  simp_rw [tex]; rw [sum_add_distrib,←sum_mul,hn,one_mul,sum_comm]
  unfold corner obs poleWidth; simp only [mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm,mul_comm,mul_assoc,add_assoc]

theorem gram_eq {r} (p σ : Fin (2*r) → ℝ) (x W : Fin r → ℝ) (η : ℝ)
    (hp : Function.Injective p) (hp' : ∀ j,p j<0) (hsep : ∀ i j,x i≠p j) (hn : ∑ i,W i=1) :
    StieltjesGram.gram r p (obs p x W) (fun j=>η*σ j)=G p (poleWidth p σ) x (tilt p x W) η := by
  ext i k
  let f : ℝ[X] := X^(i.val+k.val)
  have hf : f.natDegree≤2*r := by unfold f; rw [natDegree_X_pow]; omega
  have eq := (StieltjesGram.corner_nodes hp hp' (obs p x W) (fun j=>η*σ j) f hf).symm.trans
    (corner_expr p σ x W η hp hsep hn f hf)
  simp only [f,eval_mul,eval_pow,eval_X,pow_add] at eq
  unfold StieltjesGram.gram G
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.sum_apply,kernel,StieltjesGram.vec]
  rw [show ((den p).eval 0)⁻¹*(0^i.val*0^k.val)=(0^i.val*0^k.val)/(den p).eval 0 by ring,eq,mul_sum]
  congr 1; apply sum_congr rfl; intro j _; ring

theorem raw_inverse_error {r} (hr : 0<r) (p σ : Fin (2*r) → ℝ) (x W : Fin r → ℝ) (z η L eps : ℝ)
    (hpi : Function.Injective p) (hp : ∀ j,p j<0) (hx : Function.Injective x)
    (hz : ∀ i,z≠x i) (hw : ∀ i,0<W i) (hn : ∑ i,W i=1)
    (hσ : ∀ j,0≤σ j) (hact : ∃ j,0<σ j) (hL : 0<L) (hxl : ∀ i,L≤x i)
    (hδ : ∀ i,|ClusterGram.scale x (tilt p x W) z i|≤eps) (hη : 0<η) :
    let w:=tilt p x W
    let a:=poleWidth p σ
    let ξ:=t p a x w z η
    let Gs:=StieltjesGram.gram r p (obs p x W) (fun j=>η*σ j)
    let Kz:=StieltjesGram.vec r z ⬝ᵥ (Gs⁻¹ *ᵥ StieltjesGram.vec r z)
    |(ClusterCardinal.massScale x w z*Kz)⁻¹ -
      (StieltjesPerturb.F ξ-2*(StieltjesPerturb.F ξ)^2*corr p a x w z)| ≤
      (StieltjesPerturb.F ξ)^2*max 1 ξ*(r*(eps/L)^2) := by
  let w:=tilt p x W
  let a:=poleWidth p σ
  have sep (i) (j) : x i≠p j := by linarith [hxl i,hp j]
  have pos (i) : 0<w i := by
    unfold w tilt; apply div_pos (hw _); simp only [den,Lagrange.eval_nodal]
    exact prod_pos (fun j _ => sub_pos.mpr (by linarith [hxl i,hp j]))
  have nn (j) : 0≤a j := mul_nonneg (abs_nonneg _) (hσ _)
  have act : ∃ j,0<a j := by
    obtain ⟨j,hj⟩:=hact; refine ⟨j,mul_pos (abs_pos.mpr ?_) hj⟩
    unfold weight Lagrange.nodalWeight
    exact Finset.prod_ne_zero_iff.mpr fun i hi => inv_ne_zero (sub_ne_zero.mpr (fun h => (ne_of_mem_erase hi) (hpi h).symm))
  dsimp only; rw [gram_eq p σ x W η hpi hp sep hn]
  exact inverse_gram_error hr p a x w z η L eps hx hz pos nn act hL hxl (fun j=>(hp j).le) hδ hη
end
end StieltjesPerturbRaw