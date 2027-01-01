import P21481.PlaneNearStrip
import P21481.PlanePhiUniformDP
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


/-- Absolute integrability down to zero height on every bounded horizontal window. -/
theorem plane_source_near (h : PlaneCoordinates U X Y T)
    {c P L : ℝ} (hc : 0 < c) (hp : 1 < P) (hl : 0 < L) :
    Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioc 0 (L^2))).prod (volume.restrict (Icc (-L) L))) := by
  let S := Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T))
  let D := 3/(2*P^2)+3/(2*(1:ℝ)^2)
  let A := Ioc (0:ℝ) (L^2) ×ˢ Icc (-L) L
  have hm : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
  have he (z : ℝ × ℝ) (hz : 0 < z.1) :
      S z = deriv (planeRow c P z.1) z.2 * planeNearFlux T z.1 z.2 :=
    plane_transformed_source h hz z.2
  have hs : ContinuousOn S A := by
    intro z hz
    have hd := (plane_row_joint (y:=z.1) hc hp hz.1.1 z.2).2.1
    exact (hd.mul (plane_near_joint h z.1 hz.1.1 z.2)).continuousWithinAt.congr
      (fun w hw => he w hw.1.1) (he z hz.1.1)
  have hi := (plane_near_strip h hl).norm.const_mul D
  rw [Measure.prod_restrict] at hi ⊢
  apply hi.mono' (hs.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  change ‖S z‖ ≤ D * ‖planeNearFlux T z.1 z.2‖
  rw [he z hz.1.1,norm_mul,Real.norm_eq_abs (deriv _ _)]
  exact mul_le_mul_of_nonneg_right (plane_row_uniform_dp hc hp hz.1.1 z.2) (norm_nonneg _)

end
end P21481
