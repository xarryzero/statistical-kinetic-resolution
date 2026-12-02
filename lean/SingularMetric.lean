import ConeExample
namespace SingularMetric
noncomputable section

def va (e : ℝ) := (15+17*e)/32
def vb (e : ℝ) := (81-49*e)/32
def a (x _y z : ℝ) := x-z
def b (x y z : ℝ) := 7*x+8*y+7*z
def g (x y z : ℝ) := -4*x+7*y-4*z
def covariance (e x y z : ℝ) :=
  x^2+y^2+z^2+(1-e)*(7/4*x*y+17/16*x*z+7/4*y*z)
def rawCost (e x y z : ℝ) :=
  a x y z^2/(2*va e)+b x y z^2/(162*vb e)+g x y z^2/(81*e)
def cost (e x y z : ℝ) := rawCost e x (x+y) (3*x/4+3*y/2+z)
def safeCost (e x y z : ℝ) :=
  a x (x+y) (3*x/4+3*y/2+z)^2/(2*va e)+
  b x (x+y) (3*x/4+3*y/2+z)^2/(162*vb e)

theorem axes (e x y z : ℝ) : covariance e x y z =
    va e*(a x y z)^2/2 + vb e*(b x y z)^2/162 + e*(g x y z)^2/81 := by
  unfold covariance va vb a b g; ring

theorem resolution (u v w x y z : ℝ) : u*x+v*y+w*z =
    a u v w*a x y z/2+b u v w*b x y z/162+g u v w*g x y z/81 := by
  unfold a b g; ring

theorem positive_eigenvalues {e : ℝ} (he : 0<e) (h1 : e≤1) : 0<va e ∧ 0<vb e := by
  unfold va vb; constructor <;> linarith

theorem dual_square {e : ℝ} (he : 0<e) (h1 : e≤1) (u v w x y z t : ℝ) :
    0≤rawCost e x y z - 2*t*(u*x+v*y+w*z) + t^2*covariance e u v w := by
  obtain ⟨ha,hb⟩ := positive_eigenvalues he h1
  have eq : rawCost e x y z - 2*t*(u*x+v*y+w*z) + t^2*covariance e u v w =
      (a x y z-t*va e*a u v w)^2/(2*va e) +
      (b x y z-t*vb e*b u v w)^2/(162*vb e) +
      (g x y z-t*e*g u v w)^2/(81*e) := by
    rw [axes,resolution]; unfold rawCost; field_simp; ring
  rw [eq]; positivity

theorem dual_bound {e : ℝ} (he : 0<e) (h1 : e≤1) (u v w x y z : ℝ)
    (hv : 0<covariance e u v w) :
    (u*x+v*y+w*z)^2 /covariance e u v w ≤rawCost e x y z := by
  have t:=dual_square he h1 u v w x y z ((u*x+v*y+w*z)/covariance e u v w)
  apply (div_le_iff₀ hv).2
  have eq : rawCost e x y z - 2*((u*x+v*y+w*z)/covariance e u v w)*(u*x+v*y+w*z) +
      ((u*x+v*y+w*z)/covariance e u v w)^2*covariance e u v w =
      (rawCost e x y z * covariance e u v w - (u*x+v*y+w*z)^2)/covariance e u v w := by
    field_simp; ring
  rw [eq] at t
  have hnum := (le_div_iff₀ hv).mp t
  linarith only [hnum]

theorem finite_plane (e x y z : ℝ) (h : y=4*z) :
    cost e x y z=safeCost e x y z := by
  unfold cost safeCost rawCost
  have hg : g x (x+y) (3*x/4+3*y/2+z)=0 := by unfold g; linarith
  rw [hg]; simp

theorem safe_scale (e d x y z : ℝ) :
    safeCost e (d*x) (d*y) (d*z)=d^2*safeCost e x y z := by
  unfold safeCost a b; ring

def su (e : ℝ) := (7*e+1)/4
def sv (e : ℝ) := (1-37*e)/16
def ss (e : ℝ) := (1+243*e)/64
def det (e : ℝ) := e*(81+83*e)/64

theorem measured_contrasts (e p q : ℝ) :
    covariance e (-p+3*q/4) (p-3*q/2) q = su e*p^2+2*sv e*p*q+ss e*q^2 := by
  unfold covariance su sv ss; ring

theorem det_exact (e : ℝ) : su e*ss e-(sv e)^2=det e := by
  unfold su sv ss det; ring

end
end SingularMetric