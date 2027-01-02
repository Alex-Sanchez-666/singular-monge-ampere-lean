import P21481.PLCompare
import P21481.BLIntegralBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} {F g A : E → ℝ}

/-- Two opposite tilts have the same quadratic lower bound when centered.
The envelope cost A is measured in units of t²/2. -/
theorem bl_tilt_compare (hF : Continuous F) (hg : Continuous g)
    (hz : (∫ x in ball (0:E) R, Real.exp (-F x) * g x ∂μ) = 0)
    {a B : ℝ} (ha : a < 1/2) (hB : ∀ x ∈ ball (0:E) R, |g x| ≤ B) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (A : E → ℝ) (M : ℝ), Continuous A →
      (∀ x ∈ ball (0:E) R, 0 ≤ A x ∧ A x ≤ M) →
      (∀ x ∈ ball (0:E) R, ∀ y ∈ ball (0:E) R,
        let z := (1/2:ℝ) • x + (1/2:ℝ) • y
        t*(g x - g y) - (F x + F y - 2*F z) ≤ t^2*A z) →
      2*a * (∫ x in ball (0:E) R, Real.exp (-F x) * (g x)^2 ∂μ) ≤
        Real.exp (t^2/2*M) * (∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ) := by
  filter_upwards [(bl_uniform_exp_lower (B := B) ha).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hpos A M hA hm hxy
  have hp : 0 < t := hpos
  have plus := bl_lower_integral μ hF hg hz (a:=a) (t:=t) (fun x hx => ht _ (hB x hx))
  have minus := bl_lower_integral μ hF hg hz (a:=a) (t:=-t) (by
    intro x hx
    simpa only [mul_neg,neg_mul,neg_sq] using ht (-g x) (by rw [abs_neg]; exact hB x hx))
  rw [neg_sq] at minus
  have H := pl_exp_min μ (D:=ball (0:E) R) (f:=fun x => -F x + t*g x)
    (g:=fun x => -F x + -t*g x) (h:=fun x => -F x + t^2/2*A x)
    isOpen_ball (convex_ball _ _) (by fun_prop) (by fun_prop) (by fun_prop)
    (bl_ball_integrable μ R (by fun_prop)) (bl_ball_integrable μ R (by fun_prop))
    (bl_ball_integrable μ R (by fun_prop)) (by
      intro x hx y hy
      have h := hxy x hx y hy
      dsimp only at h
      linarith)
  have hub := bl_upper_integral μ hF hA (b:=t^2/2) (by positivity) hm
  have h := ((le_min plus minus).trans H).trans hub
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith
end P21481
