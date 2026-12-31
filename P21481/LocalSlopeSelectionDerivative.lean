import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem local_slope_selection_derivative {D : Set E} (ho : IsOpen D) {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (hx : x ∈ D) (ha : SecondExpansion f x p A) {Y : E → E}
    (hy : ∀ᶠ z in 𝓝 x, Y z ∈ slopes D f z) :
    HasFDerivAt Y A x := by
  have he := ha.slope_eq ho hx hy.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun v => x+v) (𝓝 (0:E)) (𝓝 x) := by
    simpa using (show Continuous (fun v => x+v) by fun_prop).tendsto 0
  filter_upwards [ha.slopes ho hx ε hε,ht.eventually hy] with v hv hx
  rw [he]
  exact hv _ hx

end P21481
