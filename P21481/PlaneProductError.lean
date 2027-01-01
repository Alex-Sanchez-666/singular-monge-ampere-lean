import P21481.PlaneHeightIntegral
import P21481.PlaneWeight
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Filter
namespace P21481

theorem plane_product_error {Y P : ℝ} (hy : 0 < Y) (hp : 0 < P) (M : ℝ)
    {f : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable f ((volume.restrict (Ioc 0 Y)).prod volume))
    (hb : ∀ y ∈ Ioc 0 Y, ∀ p, ‖f (y,p)‖ ≤ M/Real.sqrt y * planeWeight P p) :
    Integrable f ((volume.restrict (Ioc 0 Y)).prod volume) ∧
    |∫ z, f z ∂((volume.restrict (Ioc 0 Y)).prod volume)| ≤
      M*(2*Real.sqrt Y)*(2*P) := by
  have h := plane_height_integral (Real.sqrt_nonneg Y) M
  rw [Real.sq_sqrt hy.le] at h
  obtain ⟨hi,hv⟩ := planeWeight_mass hp
  have hd := h.1.mul_prod hi
  have he : ∀ᵐ z ∂((volume.restrict (Ioc (0:ℝ) Y)).prod (volume : Measure ℝ)),
      ‖f z‖ ≤ M/Real.sqrt z.1 * planeWeight P z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact hb _ hz _
  refine ⟨hd.mono' hm he,?_⟩
  rw [← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le hd he
  rw [integral_prod_mul (fun y : ℝ => M/Real.sqrt y) (planeWeight P),h.2,hv] at hh
  exact hh
end P21481
