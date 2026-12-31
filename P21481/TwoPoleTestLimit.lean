import P21481.DoublePoleUnitLimit
import P21481.UnitTestDilation
import P21481.HalfDoubleLimit
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem two_pole_test_limit (D : ℕ → E ≃ₗ[ℝ] E) {e : E} (he : ‖e‖ = 1)
    (ht : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop,
      unitProjection μ (D n) {x | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖} ≤ ENNReal.ofReal ε)
    {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hz : ∀ x, R ≤ ‖x‖ → f x = 0) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂unitProjection μ (D i)) atTop
      (𝓝 ((2:ℝ≥0∞)⁻¹ * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (f (r • e) + f (-(r • e))) ∂volume)) := by
  let g := fun x : E => f (R • x)
  have hg : Continuous g := hf.comp (continuous_const.smul continuous_id)
  have hz' (x : E) (hx : 1 ≤ ‖x‖) : g x = 0 := by
    apply hz
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact le_mul_of_one_le_right hR.le hx
  have h := double_pole_unit_limit μ D he ht hg (fun x => hn _) hz'
  have h' := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal R) h (Or.inr ENNReal.ofReal_ne_top)
  have hi (i : ℕ) : ENNReal.ofReal R * (2 * ∫⁻ x, ENNReal.ofReal (g x) ∂unitProjection μ (D i)) =
      2 * ∫⁻ x, ENNReal.ofReal (f x) ∂unitProjection μ (D i) := by
    rw [mul_left_comm,unit_test_dilation μ (D i) hR (fun x => ENNReal.ofReal (f x))
      hf.measurable.ennreal_ofReal]
  have hj : ENNReal.ofReal R * (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (g (r • e) + g (-(r • e))) ∂volume) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (f (r • e) + f (-(r • e))) ∂volume := by
    simp only [g,smul_neg]
    exact pole_ray_dilation hR (fun x => ENNReal.ofReal (f x + f (-x)))
      (hf.add (hf.comp continuous_neg)).measurable.ennreal_ofReal e
  simp_rw [hi,hj] at h'
  exact half_double_limit h'
end P21481
