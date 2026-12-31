import P21481.IsometryHaar
import P21481.RadialMapIsometry
import Mathlib.MeasureTheory.Group.LIntegral
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

theorem expanding_weight_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : E ≃ₗᵢ[ℝ] E) {t : ℝ} (ht : 0 < t) (b : E)
    {w : E → ℝ≥0∞} (hm : Measurable w) {L B : Set E}
    (h : ∀ p ∈ L, t • S p + b ∈ B ∧ w p ≤ w (t • S p + b)) :
    (∫⁻ p in L, w p ∂μ) ≤ ENNReal.ofReal ((t^Module.finrank ℝ E)⁻¹) *
      ∫⁻ p in B, w p ∂μ := by
  let f := fun x => t • S x + b
  have he : MeasurableEmbedding f := (Homeomorph.addRight b).measurableEmbedding.comp
    ((Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding.comp
      S.toHomeomorph.measurableEmbedding)
  have hmap : μ.map f = ENNReal.ofReal ((t^Module.finrank ℝ E)⁻¹) • μ := by
    have hsm : Measurable (fun x : E => t • x) := measurable_const_smul _
    have hadd : Measurable (fun x : E => x+b) := measurable_id.add_const _
    change μ.map ((fun x : E => x+b) ∘ ((fun x : E => t • x) ∘ S)) = _
    rw [← Measure.map_map hadd (hsm.comp S.continuous.measurable),
      ← Measure.map_map hsm S.continuous.measurable,isometry_haar_map,
      μ.map_addHaar_smul ht.ne',abs_of_pos (inv_pos.mpr (pow_pos ht _)),
      Measure.map_smul,map_add_right_eq_self]
    exact hadd.aemeasurable
  have hi : (∫⁻ p in B, w p ∂μ.map f) = ∫⁻ p in f ⁻¹' B, w (f p) ∂μ := by
    rw [he.restrict_map,lintegral_map hm he.measurable]
  rw [hmap,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul] at hi
  rw [hi]
  exact (setLIntegral_mono (hm.comp he.measurable) (fun p hp => (h p hp).2)).trans
    (lintegral_mono_set (fun p hp => (h p hp).1))

end P21481
