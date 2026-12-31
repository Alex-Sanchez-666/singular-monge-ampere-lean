import P21481.EvenPoleApprox
import P21481.UnitEvenIdentity
import P21481.UnitRadialTest
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem double_pole_unit_limit (D : ℕ → E ≃ₗ[ℝ] E) {e : E} (he : ‖e‖ = 1)
    (ht : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop,
      unitProjection μ (D n) {x | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖} ≤ ENNReal.ofReal ε)
    {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hz : ∀ x, 1 ≤ ‖x‖ → f x = 0) :
    Tendsto (fun i => 2 * ∫⁻ x, ENNReal.ofReal (f x) ∂unitProjection μ (D i)) atTop
      (𝓝 (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (f (r • e) + f (-(r • e))) ∂volume)) := by
  let g := fun x => f x + f (-x)
  have hg : Continuous g := hf.add (hf.comp continuous_neg)
  have hev (x : E) : g (-x) = g x := by simp [g,add_comm]
  have hg0 (x : E) (hx : 1 ≤ ‖x‖) : g x = 0 := by
    simp only [g,hz x hx,hz (-x) (by rwa [norm_neg]),add_zero]
  have h := even_pole_approx (fun i => unitProjection μ (D i))
    (fun i => unit_projection_mass μ (D i)) he ht hg hev hg0
    (fun i => unit_radial_test μ (D i) hg e)
  unfold g at h
  simp_rw [unit_even_identity μ _ hf.measurable hn] at h
  exact h
end P21481
