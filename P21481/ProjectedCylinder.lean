import P21481.CylinderTransverse
import P21481.CylinderGrowth
import P21481.RadialShellUpper
import P21481.DyadicMass
import P21481.DyadicShellFactor
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem projected_cylinder_finite (Q : E →L[ℝ] E)
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap)) (r : ℝ) :
    singularRadialMeasure μ (Q ⁻¹' closedBall 0 r) ≠ ∞ := by
  let K := LinearMap.ker Q.toLinearMap
  let d := Module.finrank ℝ E
  have hk : Module.finrank ℝ K + 2 ≤ d := by
    have h := Q.toLinearMap.finrank_range_add_finrank_ker
    unfold K d
    omega
  let A := Q ⁻¹' closedBall 0 r
  have ha : MeasurableSet A := Q.continuous.measurable measurableSet_closedBall
  obtain ⟨C,hC,ht⟩ := cylinder_transverse_bound Q
  let B := μ (closedBall (0:E) (C*r+2))
  let c := ((d:ℝ) * μ.real (ball (0:E) 1))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine dyadic_mass_finite _ A (ENNReal.ofReal c * B)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) ?_ ?_
  · rw [singularRadialMeasure_ball μ one_pos]
    exact ENNReal.ofReal_ne_top
  intro n
  let S := A ∩ {x | (2:ℝ)^n ≤ ‖x‖ ∧ ‖x‖ ≤ 2^n * 2}
  have hs : MeasurableSet S := ha.inter
    ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))
  have hp : 0 < (2:ℝ)^n := by positivity
  have hg := cylinder_haar_growth μ K (A:=S) (B:=C*r) hp
    (fun x hx => (ht x).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.1) hC))
    (fun _ hx => hx.2.2)
  exact (radial_shell_upper μ hs hp (fun _ hx => hx.2.1)).trans
    ((mul_le_mul_of_nonneg_left hg bot_le).trans (dyadic_shell_factor hk hc n B))
end P21481
