import P21481.PlaneGreenNormalized
import P21481.PlaneKernelUniform
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section



theorem plane_rectangle_integrable {f : ℝ × ℝ → ℝ} {a b u v : ℝ}
    (ha : 0 < a) (hf : ∀ y : ℝ, 0 < y → ∀ p : ℝ, ContinuousAt f (y,p)) :
    Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc u v))) := by
  rw [Measure.prod_restrict]
  have hc : ContinuousOn f (Icc a b ×ˢ Icc u v) :=
    fun z hz => (hf z.1 (ha.trans_le hz.1.1) z.2).continuousWithinAt
  exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end
end P21481
