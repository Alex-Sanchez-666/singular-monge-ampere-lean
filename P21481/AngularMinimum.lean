import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angular_minimum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Y : X → E} {h : X → ℝ} (hy : Measurable Y) (hh : Measurable h)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ m : E, ∀ a ∈ closedBall (0:E) R,
      (∫⁻ x, ENNReal.ofReal (‖Y x - m‖^2 / h x) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖Y x - a‖^2 / h x) ∂μ := by
  let F := fun a x => ENNReal.ofReal (‖Y x - a‖^2 / h x)
  have hm (a : E) : Measurable (F a) := by unfold F; fun_prop
  have hc (x : X) : Continuous (fun a => F a x) := by
    unfold F
    simp only [div_eq_mul_inv]
    exact ENNReal.continuous_ofReal.comp (show Continuous (fun a => ‖Y x - a‖^2 * (h x)⁻¹) by fun_prop)
  have hl : LowerSemicontinuous (fun a => ∫⁻ x, F a x ∂μ) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro a
    refine le_trans ?_ (lintegral_liminf_le (μ := μ) (u := 𝓝 a) hm)
    exact lintegral_mono fun x => ((hc x).tendsto a).liminf_eq.ge
  obtain ⟨m,_,hmin⟩ := (hl.lowerSemicontinuousOn _).exists_isMinOn
    (nonempty_closedBall.mpr hr) (isCompact_closedBall (0:E) R)
  exact ⟨m,fun a ha => hmin ha⟩

end P21481
