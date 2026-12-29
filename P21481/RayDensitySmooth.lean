import P21481.RayDensity
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ray_density_smooth {a : ℕ} (hd : Module.finrank ℝ E = a+3)
    (he : ‖e‖ = 1) :
    ContDiffOn ℝ ⊤ (inverseDensity μ (rayF e a) (rayJ e a)) {y | 0 < ⟪e,y⟫} := by
  let g (z : E) := (a:ℝ)^2+8*((a:ℝ)+2)*rayU e z
  let K := (2*((a:ℝ)+2))^(a+2)/μ.real (ball (0:E) 1)
  apply ContDiffOn.congr (f := fun z => K*((a:ℝ)+4*rayU e z)/(Real.sqrt (g z))^(a+2))
  · intro z hz
    change 0 < ⟪e,z⟫ at hz
    have hy := ray_ne_zero hz
    have hu := (rayU_bounds he hz).1
    have hg : 0 < g z := by unfold g; positivity
    have hU : ContDiffAt ℝ ⊤ (rayU e) z := by
      unfold rayU
      exact (((innerSL ℝ e).contDiff.contDiffAt).pow 2).div
        ((contDiff_norm_sq ℝ).contDiffAt) (by change ‖z‖^2 ≠ 0; positivity)
    have hG : ContDiffAt ℝ ⊤ g z :=
      contDiffAt_const.add (contDiffAt_const.mul hU)
    exact ((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul hU))).div
      ((hG.sqrt hg.ne').pow (a+2)) (pow_ne_zero _ (Real.sqrt_pos.mpr hg).ne')).contDiffWithinAt
  intro z hz
  change 0 < ⟪e,z⟫ at hz
  have hl := rayL_pos a hz
  have hx : Real.sqrt (g z) = ‖rayF e a z‖/rayL e a z := by
    unfold g
    rw [← rayF_ratio_sq a he hz,Real.sqrt_sq (by positivity)]
  rw [ray_density_formula μ hd he hz,hx]
end P21481
