import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_segment_ftc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hi : IntegrableOn g (Icc a b)) :
    (∫ t in Icc a b, g t) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)

/-- Integrate a divergence on a bounded rectangle. Only the two indicated
partial derivatives are used. -/
theorem plane_rectangle {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    {V H A D : ℝ → ℝ → ℝ}
    (hV : ∀ p ∈ Icc u v, ∀ y ∈ Icc a b, HasDerivAt (V p) (A y p) y)
    (hH : ∀ y ∈ Icc a b, ∀ p ∈ Icc u v, HasDerivAt (H y) (D y p) p)
    (ha : Integrable (Function.uncurry A)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc u v))))
    (hd : Integrable (Function.uncurry D)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc u v)))) :
    (∫ y in Icc a b, ∫ p in Icc u v, A y p + D y p) =
      (∫ p in Icc u v, V p b - V p a) + ∫ y in Icc a b, H y v - H y u := by
  have e : (∫ y in Icc a b, ∫ p in Icc u v, A y p + D y p) =
      ∫ y in Icc a b, (∫ p in Icc u v, A y p) + (∫ p in Icc u v, D y p) := by
    apply integral_congr_ae
    filter_upwards [ha.prod_right_ae,hd.prod_right_ae] with y hy hz
    exact integral_add hy hz
  have hh : Integrable (fun y => ∫ p in Icc u v, A y p) (volume.restrict (Icc a b)) := ha.integral_prod_left
  have hk : Integrable (fun y => ∫ p in Icc u v, D y p) (volume.restrict (Icc a b)) := hd.integral_prod_left
  rw [e,integral_add hh hk,integral_integral_swap ha]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,ha.prod_left_ae] with p hp hi
    exact plane_segment_ftc hab (hV p hp) hi
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,hd.prod_right_ae] with y hy hi
  exact plane_segment_ftc huv (hH y hy) hi

end
end P21481
