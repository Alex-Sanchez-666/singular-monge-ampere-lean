import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem direction_positive_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : E → ℝ} (hH : Measurable H)
    (hp : ∀ᵐ x ∂singularRadialMeasure μ, 0 < H (polarUnit x)) :
    ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < H (θ:E) := by
  let f : E → ℝ≥0∞ := fun x => if 0 < H (polarUnit x) then 0 else 1
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt measurable_const (hH.comp hu)) measurable_const measurable_const
  have hz : ∫⁻ x, f x ∂singularRadialMeasure μ = 0 := by
    apply (lintegral_eq_zero_iff hf).mpr
    filter_upwards [hp] with x hx
    simp [f,hx]
  rw [singular_polar_integral μ f hf] at hz
  have hc : 0 < sphereFactor μ := ENNReal.ofReal_pos.mpr (density_constant_pos μ)
  have hi := (mul_eq_zero.mp hz).resolve_left hc.ne'
  have he : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, (∫⁻ r in Ioi (0:ℝ), f (r • (θ:E))) = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hi
  filter_upwards [he] with θ hθ
  by_contra hn
  have hh : ∫⁻ r in Ioi (0:ℝ), f (r • (θ:E)) = ∫⁻ _ in Ioi (0:ℝ), (1:ℝ≥0∞) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hu' : polarUnit (θ:E) = θ := by simp [polarUnit]
    simp [f,polarUnit_scale (mem_Ioi.mp hr),hu',hn]
  rw [hh] at hθ
  simp at hθ

end P21481
