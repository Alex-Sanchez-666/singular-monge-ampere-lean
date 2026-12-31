import Mathlib.MeasureTheory.Group.LIntegral
import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem translated_sum_integral [NormedSpace ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : Measurable f) (h : E) (n : ℕ) :
    (∫⁻ x, ∑ i ∈ Finset.range n, f (x + (i:ℝ) • h) ∂μ) =
      n * ∫⁻ x, f x ∂μ := by
  rw [lintegral_finsetSum (f := fun (i : ℕ) x => f (x + (i:ℝ) • h)) _ (fun i _ => hf.comp (show Measurable (fun x : E => x + (i:ℝ) • h) by fun_prop))]
  simp only [lintegral_add_right_eq_self,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end P21481
