import P21481.DilationIntegral
import P21481.RadialDropLe
import P21481.DirectionalIntegral
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_integral_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {f : E → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (ho : IsOpen D) (hc : ConvexOn ℝ D f) (hb : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v)
    (hh : ∀ c : ℝ, 1 ≤ c → ∀ x, sectionDepth D f v (c • x) ≤ sectionDepth D f v x)
    (hf : (∫⁻ x, ENNReal.ofReal (sectionDepth D f v x) ∂μ) ≠ ∞) :
    (∫⁻ x in D, ENNReal.ofReal ⟪x,gradient f x⟫ ∂μ) ≤
      (Module.finrank ℝ E : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (sectionDepth D f v x) ∂μ := by
  let F := fun x => ENNReal.ofReal (sectionDepth D f v x)
  have hm : Measurable F := (depth_measurable ho hc v).ennreal_ofReal
  let T := fun (n : ℕ) (x : E) => (n:ℝ≥0∞) * (F x - F ((1+(n:ℝ)⁻¹) • x))
  have ht (n : ℕ) : Measurable (T n) := by unfold T; fun_prop
  have hu (n : ℕ) : (∫⁻ x, T n x ∂μ) ≤ (Module.finrank ℝ E : ℝ≥0∞) * ∫⁻ x, F x ∂μ :=
    dilation_integral μ hm hf n (fun x => ENNReal.ofReal_le_ofReal
      (hh _ (le_add_of_nonneg_right (by positivity)) x))
  rw [← lintegral_indicator ho.measurableSet]
  refine le_trans ?_ ((lintegral_liminf_le (u := atTop) (μ := μ) ht).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_diff_convex_interior μ hc] with x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      have hp := gradient_slope ho hc h (hx (by rwa [ho.interior_eq]))
      simpa only [liminf_const] using (liminf_le_liminf (radial_drop_le v ho h hp
        (fun y => (depth_bounds hv hb y).1)))
    rw [indicator_of_notMem h]
    exact bot_le
  simpa only [liminf_const] using (liminf_le_liminf (Eventually.of_forall (f := atTop) hu))

end P21481
