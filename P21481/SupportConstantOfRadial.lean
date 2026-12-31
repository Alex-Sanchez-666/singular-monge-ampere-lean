import Mathlib.Analysis.Normed.Module.Connected
import P21481.RadialSupportDeriv
import P21481.RadialQuotientDeriv
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem support_constant_of_radial (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (hd : 1 < Module.finrank ℝ E)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, bodyGain K θ 0 • (θ:E) ∈ (K:Set E))
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : bodyGain K x 0 = bodyGain K y 0 := by
  let f := fun z => bodyGain K z 0 / ‖z‖
  have ho : IsOpen ({(0:E)}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hc := (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hd) (0:E)).isConnected.isPreconnected
  have hf (z : E) (hz : z ∈ ({(0:E)}ᶜ : Set E)) :
      HasFDerivAt f (0 : E →L[ℝ] ℝ) z :=
    radial_quotient_deriv (h := fun w => bodyGain K w 0) hz (radial_support_deriv μ K ha hz)
  have he : f x = f y := ho.is_const_of_fderiv_eq_zero hc
    (show DifferentiableOn ℝ f _ from fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).fderiv)
    (show x ≠ 0 from norm_ne_zero_iff.mp (by rw [hx]; norm_num))
    (show y ≠ 0 from norm_ne_zero_iff.mp (by rw [hy]; norm_num))
  simpa [f,hx,hy] using he

end P21481
