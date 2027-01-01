import P21481.PlaneArsinhIntegral
open MeasureTheory Set Filter
namespace P21481

theorem plane_height_fubini {Y : ℝ} (hy : 0 < Y) {q k : ℝ → ℝ}
    (hq : Measurable q) (hk : Measurable k)
    (hi : Integrable (fun p => k p * planeHeightPrimitive (q p) Y)) :
    Integrable (fun z : ℝ × ℝ => k z.1 * Real.arsinh (q z.1/z.2))
      (volume.prod (volume.restrict (Ioc 0 Y))) ∧
    (∫ y in Ioc 0 Y, ∫ p, k p * Real.arsinh (q p/y)) =
      ∫ p, k p * planeHeightPrimitive (q p) Y := by
  have hm : Measurable (fun z : ℝ × ℝ => k z.1 * Real.arsinh (q z.1/z.2)) :=
    (hk.comp measurable_fst).mul
      (Real.continuous_arsinh.measurable.comp ((hq.comp measurable_fst).div measurable_snd))
  have he (p : ℝ) :
      (∫ y in Ioc 0 Y, ‖k p * Real.arsinh (q p/y)‖) =
        ‖k p * planeHeightPrimitive (q p) Y‖ := by
    simp_rw [norm_mul]
    rw [integral_const_mul,← (plane_arsinh_integral (q p) hy).2]
    congr 1
    rcases le_total 0 (q p) with hp|hp
    · have hn : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), 0 ≤ Real.arsinh (q p/y) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
        exact Real.arsinh_nonneg_iff.mpr (div_nonneg hp hy'.1.le)
      rw [Real.norm_of_nonneg (integral_nonneg_of_ae hn)]
      exact integral_congr_ae (hn.mono fun _ h => Real.norm_of_nonneg h)
    have hn : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), Real.arsinh (q p/y) ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
      exact Real.arsinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg hp hy'.1.le)
    rw [Real.norm_eq_abs,abs_of_nonpos (integral_nonpos_of_ae hn),← integral_neg]
    exact integral_congr_ae (hn.mono fun _ h => by dsimp only; rw [Real.norm_eq_abs,abs_of_nonpos h])
  have hprod : Integrable (fun z : ℝ × ℝ => k z.1 * Real.arsinh (q z.1/z.2))
      (volume.prod (volume.restrict (Ioc 0 Y))) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun p => (plane_arsinh_integral (q p) hy).1.const_mul (k p),?_⟩
    simp_rw [he]
    exact hi.norm
  refine ⟨hprod,?_⟩
  rw [← integral_integral_swap (f := fun p y => k p * Real.arsinh (q p/y)) hprod]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    dsimp only
    rw [integral_const_mul,(plane_arsinh_integral (q p) hy).2]
end P21481
