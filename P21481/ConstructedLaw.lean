import P21481.RadialImageChange
import P21481.GradientTransport
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {J : E → E →L[ℝ] E} {u : E → ℝ}

theorem constructed_gradient_law (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hX : MeasurableSet X) (hJ : ∀ y ∈ X, HasFDerivAt F (J y) y)
    (hi : InjOn F X) (hB : MapsTo F X (ball 0 1))
    (hcov : ∀ᵐ x ∂rankLaw μ, x ∈ F '' X)
    (hs : ∀ y ∈ X, y ∈ slopes (ball 0 1) u (F y)) :
    (rankLaw μ).map (gradient u) =
      μ.withDensity (fun y => ENNReal.ofReal (X.indicator (inverseDensity μ F J) y)) := by
  have he : (fun y => ENNReal.ofReal (X.indicator (inverseDensity μ F J) y)) =
      X.indicator (fun y => ENNReal.ofReal (inverseDensity μ F J y)) := by
    funext y
    by_cases h : y ∈ X <;> simp [h]
  rw [he,withDensity_indicator hX]
  ext1 A hA
  rw [Measure.map_apply (gradient_measurable _) hA,← radial_image_change μ hX hJ hi hA]
  have hb : F '' (X ∩ A) ⊆ ball (0:E) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact hB hy.1
  have hm : rankLaw μ (F '' (X ∩ A)) = singularRadialMeasure μ (F '' (X ∩ A)) := by
    rw [rankLaw,Measure.restrict_apply' measurableSet_ball,inter_eq_self_of_subset_left hb]
  rw [← hm]
  apply measure_congr
  filter_upwards [hcov,rank_differentiable_ae μ hc] with x hx hd
  obtain ⟨y,hy,rfl⟩ := hx
  apply propext
  change gradient u (F y) ∈ A ↔ F y ∈ F '' (X ∩ A)
  rw [gradient_eq_slope isOpen_ball (hB hy) hd (hs y hy)]
  constructor
  · exact fun h => ⟨y,⟨hy,h⟩,rfl⟩
  rintro ⟨z,hz,h⟩
  exact hi hz.1 hy h ▸ hz.2
end P21481
