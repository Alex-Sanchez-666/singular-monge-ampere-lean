import P21481.SoftErrorIntegral
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem position_fatou {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (F n) μ)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    {A C : ℝ≥0∞} (hc : C ≠ ∞) {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hl : ∀ n, (∫⁻ y, F n y ∂μ) ≤ A + C * e n) :
    (∫⁻ y, f y ∂μ) ≤ A := by
  have hlim : Tendsto (fun n => A + C * e n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add
      (ENNReal.Tendsto.const_mul (a := C) he (Or.inr hc))
  have h := lintegral_liminf_le' (μ := μ) (u := atTop) hm
  rw [lintegral_congr_ae (ht.mono fun y hy => hy.liminf_eq)] at h
  exact h.trans ((liminf_le_liminf (Eventually.of_forall hl)).trans_eq hlim.liminf_eq)

end P21481
