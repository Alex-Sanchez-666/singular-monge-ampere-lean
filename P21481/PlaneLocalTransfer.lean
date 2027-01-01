import P21481.PlaneAxisDilate
import Mathlib.Topology.MetricSpace.Algebra
open Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem plane_local_transfer {f : E → ℝ} {M : ℝ → ℝ} {e : E} {c : ℝ}
    (hm : ∀ᶠ R in atTop, 0 < M R)
    (hs : Tendsto (fun R => Real.log R/R^2*M R) atTop (𝓝 c))
    (h : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x)/M R)
      (fun x => ⟪x,e⟫^2) atTop) :
    TendstoLocallyUniformly (fun R : ℝ => fun x => Real.log R/R^2*f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop := by
  have hu := (hs.tendstoUniformly_const (α := E)).tendstoLocallyUniformly
  apply (hu.mul₀ h continuous_const (by fun_prop)).congr_inseparable
  filter_upwards [hm] with R hR
  intro x
  apply Inseparable.of_eq
  simp only [Pi.mul_apply]
  field_simp
end P21481
