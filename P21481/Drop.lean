import P21481.Increment
import P21481.Threshold
import P21481.Sections
open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Small volume at height t forces a drop of at least t/(4r) in
the normalized averages from radius 2r to radius r. -/
theorem average_drop (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu : ContinuousOn u (closedBall (0:E) 1)) (hc : ConvexOn ℝ (closedBall (0:E) 1) u)
    (hu0 : u 0 = 0) {m : ℝ} (hm : 0 < m)
    (hl : ∀ s ⊆ ball (0:E) 1, MeasurableSet s →
      ENNReal.ofReal m * singularRadialMeasure μ s ≤ μ (slopeImage (closedBall 0 1) u s))
    {r t : ℝ} (hr : 0 < r) (hr2 : 2*r ≤ 1) (ht : 0 < t)
    (hv : μ.real (sectionAt (closedBall (0:E) 1) u t) ≤ m * (r/2)) :
    t / (4*r) ≤ radialAverage μ u (2*r) - radialAverage μ u r := by
  let B := closedBall (0:E) r
  let A := {x | x ∈ B ∧ defect u x ≤ t}
  have hB : B ⊆ ball (0:E) 1 := closedBall_subset_ball (by linarith)
  have hs : A ⊆ ball (0:E) 1 := fun _ hx => hB hx.1
  have h2 : ∀ x ∈ B, (2:ℝ) • x ∈ closedBall (0:E) 1 := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa [B] using hx
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have h1 := hu.mono (hB.trans ball_subset_closedBall)
  have hu2 : ContinuousOn (fun x => u ((2:ℝ) • x)) B :=
    hu.comp (continuous_const.smul continuous_id).continuousOn h2
  have hg : ContinuousOn (defect u) B := hu2.sub (continuousOn_const.mul h1)
  have hA : MeasurableSet A := (isClosed_closedBall.isClosed_le hg continuousOn_const).measurableSet
  have hfin : μ (sectionAt (closedBall (0:E) 1) u t) ≠ ⊤ :=
    (sectionAt_isCompact zero_lt_one ht.le (Set.Subset.refl _) hu).measure_lt_top.ne
  have hma := (hl A hs hA).trans (measure_mono (low_defect_image h2))
  have hvol := ENNReal.toReal_mono hfin hma
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le] at hvol
  have hlo : (singularRadialMeasure μ).real A ≤ r/2 :=
    (mul_le_mul_iff_right₀ hm).mp (hvol.trans hv)
  have hi := threshold_integral (singularRadialMeasure μ) hr ht measurableSet_closedBall
    (singularRadialMeasure_closedBall μ hr) (radial_integrable μ hr hg)
    (fun x hx => defect_nonneg hc (by simp) hu0 (h2 x hx)) hA hlo
  rw [defect_integral μ hr h1 hu2] at hi
  apply (div_le_iff₀ (by positivity : 0 < 4*r)).mpr
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith
end P21481
