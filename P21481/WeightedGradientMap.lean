import P21481.ProjectedGradientAt
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

theorem weighted_gradient_map (μ : Measure E) [μ.IsAddHaarMeasure]
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) (ν : Measure W) [ν.IsAddHaarMeasure]
    {D : Set E} (ho : IsOpen D) {f : E → ℝ} {G : W → ℝ}
    (hf : ConvexOn ℝ D f)
    (hg : ∀ x ∈ D, f x = G (T (W.orthogonalProjectionOnto x)))
    (hc : ConvexOn ℝ ((T ∘ W.orthogonalProjectionOnto) '' D) G)
    {w : W → ℝ≥0∞} (hw : (μ.restrict D).map (T ∘ W.orthogonalProjectionOnto) = ν.withDensity w) :
    ((ν.withDensity w).map (gradient G)).map
      (fun z : W => (LinearMap.adjoint T.toLinearMap z : E)) =
        (μ.restrict D).map (gradient f) := by
  let P := T ∘ W.orthogonalProjectionOnto
  have hp : Measurable P :=
    (T.toLinearMap.continuous_of_finiteDimensional.comp W.orthogonalProjectionOnto.continuous).measurable
  have ha : Measurable (fun z : W => (LinearMap.adjoint T.toLinearMap z : E)) :=
    (continuous_subtype_val.comp (LinearMap.adjoint T.toLinearMap).continuous_of_finiteDimensional).measurable
  have hD := ae_diff_convex_interior μ hf
  rw [ho.interior_eq] at hD
  have hO := ae_diff_convex_interior ν hc
  rw [(open_projection W T ho).interior_eq] at hO
  have hab : (μ.restrict D).map P ≪ ν := by
    rw [show (μ.restrict D).map P = ν.withDensity w from hw]
    exact withDensity_absolutelyContinuous _ _
  rw [← hw,Measure.map_map (gradient_measurable G) hp,
    Measure.map_map ha ((gradient_measurable G).comp hp)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hD,
    ae_of_ae_map hp.aemeasurable (hab.ae_le hO)] with x hx hdx hdy
  exact (projected_gradient_at W T ho hg hc hx (hdx hx) (hdy ⟨x,hx,rfl⟩)).symm

end P21481
