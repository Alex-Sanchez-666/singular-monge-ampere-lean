import P21481.PlaneGreenOfEquation
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- Value of the partial Legendre transform at the maximizing abscissa T. -/
def planeLegendre (U : ℝ × ℝ → ℝ) (T : ℝ → ℝ → ℝ) (p y : ℝ) :=
  p*T p y - U (T p y,y)

def planeAsinh (T : ℝ → ℝ → ℝ) (y p : ℝ) := Real.arsinh (T p y / |y|)

def planeQ (T : ℝ → ℝ → ℝ) (y p : ℝ) :=
  (planeAsinh T y p + planeAsinh T (-y) p)/2

def planeCovector (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem planeCovector_apply (a b : ℝ) (z : ℝ × ℝ) :
    planeCovector a b z = a*z.1 + b*z.2 := rfl

/-- X and Y are the components of a supporting gradient. -/
structure PlaneCoordinates (U X Y : ℝ × ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop where
  support : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v)
  vertical : Continuous Y
  inverse : ∀ p y, X (T p y,y) = p
  continuous : Continuous (Function.uncurry T)

/-- Classical determinant equation in orthonormal coordinates away from the axis. -/
def PlaneHessian (c : ℝ) (X Y : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, y ≠ 0 → ∃ a b d : ℝ, 0 < a ∧
    HasFDerivAt X (planeCovector a b) (x,y) ∧
    HasFDerivAt Y (planeCovector b d) (x,y) ∧
    a*d-b^2 = c/Real.sqrt (x^2+y^2)

end
end P21481
