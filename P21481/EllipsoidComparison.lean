import P21481.EllipsoidMass
import P21481.VolumeFactor
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Taking B = L/l gives s = t/l in the principal coordinates. -/
theorem ellipsoid_ball_mass (T B : E ≃ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (hBT : ∀ x : E, B (T x) = s • x) {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ (T '' ball (0:E) r) =
      ENNReal.ofReal r * (ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)) := by
  have hset : T '' ball (0:E) r = {x | ‖B x‖ < s*r} := by
    ext x
    obtain ⟨z,rfl⟩ := T.surjective x
    change T z ∈ T '' ball (0:E) r ↔ ‖B (T z)‖ < s*r
    rw [hBT,norm_smul,Real.norm_of_nonneg hs.le,
      mul_lt_mul_iff_right₀ hs]
    simp [T.injective.eq_iff]
  rw [hset,radial_ellipsoid μ B (mul_pos hs hr),ENNReal.ofReal_mul hs.le,mul_assoc,
    mul_left_comm]

theorem normalized_ball_comparison (T L B : E ≃ₗ[ℝ] E) {s t r : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hr : 0 < r)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) (hBT : ∀ x : E, B (T x) = s • x)
    {D : Set E} {u : E → ℝ} {c C : ℝ}
    (hb : ENNReal.ofReal c * singularRadialMeasure μ (T '' ball (0:E) r) ≤
      μ (slopeImage D u (T '' ball 0 r)) ∧
      μ (slopeImage D u (T '' ball 0 r)) ≤
        ENNReal.ofReal C * singularRadialMeasure μ (T '' ball (0:E) r)) :
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    let V := μ (slopeImage (T ⁻¹' D) (fun x => u (T x)/t) (ball (0:E) r))
    ENNReal.ofReal c * (ENNReal.ofReal r * P) ≤ ENNReal.ofReal (volumeFactor L) * V ∧
      ENNReal.ofReal (volumeFactor L) * V ≤ ENNReal.ofReal C * (ENNReal.ofReal r * P) := by
  rw [ellipsoid_ball_mass μ T B hs hBT hr,
    slope_volume_transform μ T L ht hpair] at hb
  exact hb
end P21481
