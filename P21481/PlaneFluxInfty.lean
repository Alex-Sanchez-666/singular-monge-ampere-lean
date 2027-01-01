import P21481.PlaneFluxUpper
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_infty {c P C : ℝ} (hc : 0 < c) (hp : 1 < P) (hC : 0 ≤ C)
    {B : ℝ → ℝ → ℝ}
    (hb : ∀ᶠ y in atTop, ∀ p, planeTrace B p y ≤ C*Real.sqrt (1+|p|+Real.sqrt (4*c*y))) :
    Tendsto (fun y => ∫ p, planeFlux c P B p y) atTop (𝓝 0) := by
  have ht : Tendsto (fun y => Real.sqrt (4*c*y)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 4*c))
  have hl : Tendsto (fun y => 19392*C*P/Real.sqrt (Real.sqrt (4*c*y))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hb,ht.eventually (eventually_ge_atTop P),eventually_gt_atTop (0:ℝ)] with y h hP hy
  exact planeFlux_upper_integral hc hp hy hP (Real.sq_sqrt (by positivity)) hC B h

end
end P21481
