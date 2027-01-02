import P21481.GradientTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem ordered_pushforward_test [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {Q R : E → E}
    (hq : Measurable Q) (hr : Measurable R) (he : ν.map Q = ν.map R)
    {D : E → ℝ} (hd : Continuous D) (hle : ∀ᵐ x ∂ν, D (Q x) ≤ D (R x)) :
    ∀ᵐ x ∂ν, D (Q x) = D (R x) := by
  let f := fun y => Real.arctan (D y)
  have hf : Continuous f := Real.continuous_arctan.comp hd
  have hi (T : E → E) (ht : Measurable T) : Integrable (fun x => f (T x)) ν := by
    apply Integrable.of_bound (hf.measurable.comp ht).aestronglyMeasurable (Real.pi/2)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (D (T x))],
        Real.arctan_lt_pi_div_two _⟩).le
  have eq : ∫ x, f (Q x) ∂ν = ∫ x, f (R x) ∂ν := by
    rw [← integral_map hq.aemeasurable hf.aestronglyMeasurable,he,
      integral_map hr.aemeasurable hf.aestronglyMeasurable]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (hle.mono fun _ h => sub_nonneg.mpr (Real.arctan_strictMono.monotone h))
    ((hi R hr).sub (hi Q hq))).mp (by rw [integral_sub (hi R hr) (hi Q hq),eq,sub_self])
  filter_upwards [hz] with x hx
  exact Real.arctan_strictMono.injective (sub_eq_zero.mp hx).symm
end P21481
