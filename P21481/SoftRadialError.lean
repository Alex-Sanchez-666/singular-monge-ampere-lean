import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481

open Topology

/-- Squared radial correction for the factor r/(r+η). -/
noncomputable def softRadialError (b η r : ℝ) :=
  (η / (r+η)^2)^2 * (r ^ (2-b) / (b*(b-1)))

theorem softRadialError_bound {b η r : ℝ} (hb : 1 < b) (he : 0 ≤ η) (hr : 0 < r) :
    0 ≤ softRadialError b η r ∧
    softRadialError b η r ≤ 1 / (b*r^b) * (b-1)⁻¹ := by
  have hp : 0 < b := by linarith
  have hq := sub_pos.mpr hb
  have hs : η * r ≤ (r+η)^2 := by nlinarith
  unfold softRadialError
  refine ⟨by positivity,?_⟩
  rw [Real.rpow_sub hr,Real.rpow_two]
  have hx := pow_le_pow_left₀ (by positivity) hs 2
  field_simp
  nlinarith only [hx]

theorem softRadialError_zero {b r : ℝ} (hr : 0 < r) :
    Tendsto (fun η => softRadialError b η r) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun η => softRadialError b η r) 0 := by
    unfold softRadialError
    fun_prop (disch := positivity)
  simpa [softRadialError] using (hc.continuousWithinAt (s := Ioi 0)).tendsto

end P21481
