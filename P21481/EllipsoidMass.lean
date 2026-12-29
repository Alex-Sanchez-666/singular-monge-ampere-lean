import P21481.SingularPolar
open Set Metric MeasureTheory
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- I(L) for the angular probability measure. -/
noncomputable def angularMoment (μ : Measure E) (L : E →ₗ[ℝ] E) : ℝ≥0∞ :=
  sphereFactor μ * ∫⁻ θ, ENNReal.ofReal (‖L (θ:E)‖⁻¹) ∂μ.toSphere

theorem radial_ellipsoid (L : E ≃ₗ[ℝ] E) {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ {x | ‖L x‖ < r} =
      ENNReal.ofReal r * angularMoment μ (L:E →ₗ[ℝ] E) := by
  let A := {x : E | ‖L x‖ < r}
  have hc : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have hA : MeasurableSet A := (isOpen_lt hc.norm continuous_const).measurableSet
  rw [← lintegral_indicator_one hA,
    singular_polar_integral μ _ (measurable_one.indicator hA)]
  have hint (θ : sphere (0:E) 1) :
      ∫⁻ s in Ioi (0:ℝ), A.indicator (1 : E → ℝ≥0∞) (s • (θ:E)) ∂volume =
        ENNReal.ofReal r * ENNReal.ofReal (‖L (θ:E)‖⁻¹) := by
    have hn : 0 < ‖L (θ:E)‖ := by
      apply norm_pos_iff.mpr
      intro h
      have h0 := L.injective (h.trans (map_zero L).symm)
      have h1 : ‖(θ:E)‖ = 1 := by simp
      simp [h0] at h1
    have heq : EqOn (fun s : ℝ => A.indicator (1 : E → ℝ≥0∞) (s • (θ:E)))
        ((Iio (r / ‖L (θ:E)‖)).indicator 1) (Ioi (0:ℝ)) := by
      intro s hs
      have hs' : 0 < s := hs
      simp only [A,indicator,mem_ofPred_eq,map_smul,norm_smul,Real.norm_of_nonneg hs'.le,
        mem_Iio,lt_div_iff₀ hn,Pi.one_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,
      sub_zero,div_eq_mul_inv,ENNReal.ofReal_mul hr.le]
  change sphereFactor μ * (∫⁻ θ, ∫⁻ s in Ioi (0:ℝ),
    A.indicator (1 : E → ℝ≥0∞) (s • (θ:E)) ∂volume ∂μ.toSphere) = _
  simp_rw [hint]
  rw [lintegral_const_mul _ (by fun_prop),mul_left_comm]
  rfl
end P21481
