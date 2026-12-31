import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def polarRay (B : ℝ → NonemptyCompacts E) (v : ℝ) (θ : E) : ℝ :=
  (ENNReal.ofReal v / ENNReal.ofReal (bodyGain (B v) θ 0)).toReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polarRay_eq (B : ℝ → NonemptyCompacts E) {v : ℝ} (hv : 0 < v) {θ : E}
    (hp : 0 < bodyGain (B v) θ 0) : polarRay B v θ = v / bodyGain (B v) θ 0 := by
  rw [polarRay,div_eq_mul_inv,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hv.le,ENNReal.toReal_ofReal hp.le,div_eq_mul_inv]

theorem polarRay_integral (α : Measure E) (B : ℝ → NonemptyCompacts E)
    {v : ℝ} (hf : polarMass α B v ≠ ∞) :
    Integrable (polarRay B v) α ∧ (∫ θ, polarRay B v θ ∂α) = (polarMass α B v).toReal := by
  have hm : Measurable (fun θ => ENNReal.ofReal v / ENNReal.ofReal (bodyGain (B v) θ 0)) :=
    measurable_const.div (bodyGain_rank_continuous _ _).measurable.ennreal_ofReal
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    integral_toReal hm.aemeasurable (ae_lt_top hm hf)⟩

end P21481
