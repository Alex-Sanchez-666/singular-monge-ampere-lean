import P21481.PlaneShell
import P21481.PlaneHeightIntegral
import P21481.PlaneSliceGrowth
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_block_growth (h : PlaneCoordinates U X Y T)
    {t C : ℝ} (ht : 1 ≤ t) (hc : 1 ≤ C)
    (hn : ∀ q : ℝ, |q| ≤ 2*t^4 → |T q 0| ≤ C*t^6)
    (hm : ∀ q u : ℝ, |q| ≤ 2*t^4 → |u| ≤ (t^4)^2 → |Y (T q u,u)| ≤ C*t^2) :
    (∫ z in planeBlock (t^4), ‖planeNearFlux T z.1 z.2‖ ∂volume.prod volume) ≤
      44*C*t^11 := by
  have ht0 := zero_lt_one.trans_le ht
  have hl : 0 < t^4 := by positivity
  have hi := (plane_near_strip h hl).norm
  obtain ⟨hi',he⟩ := plane_height_integral hl.le (22*C*t^7)
  unfold planeBlock
  simp only [Function.uncurry] at hi
  rw [← Measure.prod_restrict, integral_prod _ hi]
  have hh := integral_mono_ae hi.integral_prod_left hi'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      simpa only [Real.norm_eq_abs,Function.uncurry] using
        plane_slice_growth h ht hc hy hn hm)
  rw [he] at hh
  exact hh.trans_eq (by ring)

end
end P21481
