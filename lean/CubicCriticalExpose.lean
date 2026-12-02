import CubicCriticalRoot

open Set Filter Topology
noncomputable section
namespace CubicCriticalExpose
open CubicCritical

def m (j : ℕ) (t β l h x p : ℝ) :=
  t*h^j+(1-t-h^3*p)*(h*S β h x)^j+h^3*p*l^j

def witnessPotential (t β l h x p : ℝ) :=
  let a := m 1 t β l h x p
  let b := m 2 t β l h x p-m 3 t β l h x p/l
  let c := m 3 t β l h x p-b/l
  CubicContact.poly a b c

theorem factor {t β l h x : ℝ} (odds : (1-t)*β=t) (ln : l≠0)
    (dp : D β l h x≠0) (root : F t β l h x (P t β l h x)=0) (y : ℝ) :
    let p:=P t β l h x
    let s:=h*S β h x
    witnessPotential t β l h x p y - witnessPotential t β l h x p s =
      (y-s)^2*h^2*Q3 t β l h x p*(y-l) := by
  let p := P t β l h x
  let v := S β h x
  let s := h*v
  let A := m 1 t β l h x p
  let B := m 2 t β l h x p-m 3 t β l h x p/l
  let C := m 3 t β l h x p-B/l
  have line : A=h^3*((1-t)*x+p*(l-s)) := by
    dsimp [A,m,s,v,S]
    linear_combination -h*odds
  have sq : m 2 t β l h x p=h^2*(M2 t β h x+h*p*(l^2-s^2)) := by
    dsimp [m,s,v,M2];ring
  have cube : m 3 t β l h x p=h^3*(M3 t β h x+p*(l^3-s^3)) := by
    dsimp [m,s,v,M3];ring
  have b2 : B=h^2*Q2 t β l h x p := by dsimp only [B];rw [sq,cube];unfold Q2;dsimp only [s,v];ring
  have b3 : C=h^2*Q3 t β l h x p := by dsimp only [C];rw [cube,b2];unfold Q3;dsimp only [s,v];ring
  have zeroP : N t β l h x+p*D β l h x=0 := by
    change N t β l h x+(-N t β l h x/D β l h x)*D β l h x=0
    rw [div_mul_cancel₀ _ dp,add_neg_cancel]
  have der : A+2*B*s+3*C*s^2=0 := by
    rw [line,b2,b3]
    calc
      _ = h^3*F t β l h x p := by dsimp only [s,v,F];ring
      _ = 0 := by rw [show F t β l h x p=0 from root,mul_zero]
  have remote : B+C*(l+2*s)=0 := by
    rw [b2,b3]
    calc
      _ = h^3*(N t β l h x+p*D β l h x) := by
        unfold Q3 Q2 N D
        dsimp only [s,v]
        field_simp [ln]
        ring
      _ = 0 := by rw [zeroP,mul_zero]
  change CubicContact.poly A B C y-CubicContact.poly A B C s=_
  rw [CubicContact.factor der]
  change (y-s)^2*(B+C*(y+2*s))=(y-s)^2*h^2*Q3 t β l h x p*(y-l)
  rw [show (y-s)^2*h^2*Q3 t β l h x p=(y-s)^2*C by rw [b3];ring]
  linear_combination (y-s)^2*remote

/-- Uniformity on the compact interval of scaled companion coordinates.
The second parameter is allowed to range over its entire O(h) tube. -/
theorem parameters (Good : ℝ→ℝ→ℝ→Prop) (op : IsOpen {z : (ℝ×ℝ)×ℝ | Good z.1.1 z.1.2 z.2})
    (c B C : ℝ) (base : ∀ x, |x|≤B → Good 0 c x) :
    ∀ᶠh : ℝ in 𝓝 0,∀p x : ℝ,|p-c|≤C*|h| → |x|≤B → Good h p x := by
  let K := Icc (-B) B
  have sub : ({(0,c)} : Set (ℝ×ℝ)) ×ˢ K ⊆ {z : (ℝ×ℝ)×ℝ | Good z.1.1 z.1.2 z.2} := by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    exact base x (abs_le.mpr hx)
  obtain ⟨V,U,vo,_,cen,inc,all⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (singleton_subset_iff.mp cen))
  have ev : ∀ᶠh : ℝ in 𝓝 0, |h|<ε ∧ C*|h|<ε := by
    have abs0 : Tendsto (fun h : ℝ=>|h|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0:ℝ))
    have prod : Tendsto (fun h : ℝ=>C*|h|) (𝓝 0) (𝓝 0) := by simpa using abs0.const_mul C
    exact (abs0.eventually_lt_const ep).and (prod.eventually_lt_const ep)
  filter_upwards [ev] with h sm
  intro p x he hx
  apply @all ((h,p),x) (mk_mem_prod (ball ?_) (inc (show x∈K from abs_le.mp hx)))
  change dist (h,p) (0,c)<ε
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
  exact ⟨sm.1,he.trans_lt sm.2⟩

theorem active {t β l : ℝ} (tp : 0<t) (la : t<1) (odds : (1-t)*β=t)
    (ends : l=-(1:ℝ)/2 ∨ l=1/2) :
    ∃C : ℝ,0<C ∧ ∀ᶠh : ℝ in 𝓝 0, l*h<0 →
      ∃x p : ℝ, 0<p ∧ p<1-t ∧ |h*S β h x|<1/2 ∧
      |p-leading β l*h^3|≤C*|h|^4 ∧
      (∀y∈Icc (-(1:ℝ)/2) (1/2), witnessPotential t β l h x (P t β l h x) (h*S β h x)≤
        witnessPotential t β l h x (P t β l h x) y) ∧
      witnessPotential t β l h x (P t β l h x) l=witnessPotential t β l h x (P t β l h x) (h*S β h x) ∧
      p=h^3*P t β l h x := by
  have half : l^2=1/4 := by rcases ends with e|e <;> rw [e] <;> norm_num
  have ln : l≠0 := by intro e;rw [e] at half;norm_num at half
  have bp : 0<β := pos_of_mul_pos_right (tp.trans_eq odds.symm) (sub_pos.mpr la).le
  obtain ⟨B,C,_,cp,roots⟩ := CubicCriticalRoot.root la odds half
  let c := leading β l
  let Good := fun h p x => l*p<0 ∧ h^3*p<1-t ∧ |h*S β h x|<1/2 ∧ l*Q3 t β l h x p<0
  have op : IsOpen {z : (ℝ×ℝ)×ℝ | Good z.1.1 z.1.2 z.2} := by
    change IsOpen ( {z : (ℝ×ℝ)×ℝ | l*z.1.2<0} ∩ ({z : (ℝ×ℝ)×ℝ | z.1.1^3*z.1.2<1-t} ∩
      ({z : (ℝ×ℝ)×ℝ | |z.1.1*S β z.1.1 z.2|<1/2} ∩ {z : (ℝ×ℝ)×ℝ | l*Q3 t β l z.1.1 z.2 z.1.2<0})))
    apply IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    apply IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    apply IsOpen.inter (isOpen_lt (by unfold S;fun_prop) continuous_const)
    apply isOpen_lt _ continuous_const
    simp only [Q3,Q2,M3,M2,S,div_eq_mul_inv]
    fun_prop
  have base' (x : ℝ) (_ : |x|≤B) : Good 0 c x := by
    have raw := (base odds half x).1
    have e : Q3 t β l 0 x c= -β/l := by simp [Q3,Q2,raw];ring
    dsimp only [Good]
    rw [e]
    refine ⟨?_,by simpa using sub_pos.mpr la,by norm_num,?_⟩
    · dsimp [c,leading]; rcases ends with el|el <;> rw [el] <;> norm_num <;> nlinarith only [bp,sq_nonneg β]
    · rw [show l*(-β/l)= -β by field_simp;ring]; linarith
  refine ⟨C,cp,?_⟩
  filter_upwards [roots,parameters Good op c B C base'] with h hr hp
  intro side
  obtain ⟨x,bx,dp,rr,close,err⟩ := hr
  let P' := P t β l h x
  obtain ⟨pneg,pm,sc,qneg⟩ := hp P' x close bx
  have fac := factor odds ln dp.ne' rr
  have pos : 0<h^3*P' := by
    rcases ends with el|el
    · rw [el] at pneg side
      exact mul_pos (pow_pos (by linarith) _) (by linarith)
    · rw [el] at pneg side
      have hneg : h<0 := by linarith
      exact mul_pos_of_neg_of_neg (Odd.pow_neg (by decide : Odd 3) hneg) (by linarith)
  refine ⟨x,h^3*P',pos,pm,sc,err,?_,?_,rfl⟩
  · intro y hy
    apply sub_nonneg.mp
    rw [fac y]
    have bound : 0≤Q3 t β l h x P'*(y-l) := by
      rcases ends with el|el
      · rw [el] at qneg ⊢
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hy.1)
      · rw [el] at qneg ⊢
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hy.2)
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (y-h*S β h x)) (sq_nonneg h)) bound]
  · exact sub_eq_zero.mp (by rw [fac l];ring)

end CubicCriticalExpose
#print axioms CubicCriticalExpose.active


