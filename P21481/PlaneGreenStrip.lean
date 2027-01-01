import P21481.PlaneGreenBox
import P21481.PlaneExpandStrip
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_green_strip {c P a b : ℝ} (hc : 0 < c) (hp : 1 < P)
    (ha : 0 < a) (hab : a ≤ b)
    {B Q : ℝ → ℝ → ℝ} (he : PlaneEquation c B Q)
    (hi : ∀ R ≥ (0:ℝ), PlaneBoxIntegrable c P B Q a b (-R) R)
    (hs : Integrable (Function.uncurry (planeSource c P B Q))
      ((volume.restrict (Icc a b)).prod volume))
    (hf : ∀ t > 0, Integrable (fun p => planeFlux c P B p t))
    (hl : Tendsto (fun R : ℝ => ∫ y in Icc a b, planeSide c P B Q y R -
      planeSide c P B Q y (-R)) atTop (𝓝 0)) :
    c * (∫ y in Icc a b, ∫ p, planeSource c P B Q y p) =
      (∫ p, planeFlux c P B p b) - ∫ p, planeFlux c P B p a := by
  have hx := hf b (ha.trans_le hab)
  have hy := hf a ha
  have hd : Integrable (fun p => planeFlux c P B p b - planeFlux c P B p a) := hx.sub hy
  have hr := (plane_expand hd).add hl
  rw [add_zero,integral_sub hx hy] at hr
  refine tendsto_nhds_unique (((plane_expand_strip hs).const_mul c).congr' ?_) hr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact plane_green_box hc hp ha hab (neg_le_self hR) he (hi R hR)

end
end P21481
