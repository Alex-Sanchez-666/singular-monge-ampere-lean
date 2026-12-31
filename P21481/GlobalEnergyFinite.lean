import P21481.CompactWeightIntegrable
import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem global_energy_finite {U V : E → ℝ} {Z : E → E} {K L P : NNReal}
    (hu : LipschitzWith K U) (hv : LipschitzWith L V) (hz : LipschitzWith P Z)
    (hc : ConvexOn ℝ univ V) (hs : ContDiff ℝ 2 V) {δ : ℝ} (hd : 0 < δ) :
    (∫⁻ x, jacobianEnergy (compactWeight U V δ x) (fderiv ℝ Z x).toLinearMap
      (shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ) ∂μ) ≠ ∞ := by
  have hh := compactWeight_integrable μ hu hv hd
  have hi := (lintegral_ofReal_ne_top_iff_integrable hh.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr hh
  let M := ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ((P:ℝ)^2 / δ))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hi (show M ≠ ∞ from ENNReal.ofReal_ne_top)) ?_
  rw [← lintegral_mul_const' _ _ (show M ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  have hp := convex_hessian_nonneg hc hs x
  exact jacobianEnergy_bound (K := P) hd (C := (fderiv ℝ (gradient V) x).toLinearMap) hp
    (shiftedInverse_apply hd hp) (fun v => ((fderiv ℝ Z x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hz) (norm_nonneg v)))

end P21481
