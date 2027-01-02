import P21481.ThinCoords

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

noncomputable def axialMass (p s : ℝ) :=
  ∫⁻ t in Ioo s (1/2), ENNReal.ofReal (t ^ p)

theorem thin_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] (e : (ℝ × F) ≃L[ℝ] E)
    (hu : ∀ t z, ‖e (t,z)‖ ≤ |t| + ‖z‖)
    (hl : ∀ t z, |t| ≤ ‖e (t,z)‖)
    (hd : 2 ≤ Module.finrank ℝ E) :
    let p := 1 - (Module.finrank ℝ E:ℝ)
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ s ∈ Ioo (0:ℝ) (1/8),
      c * (ENNReal.ofReal ((2:ℝ)^p) * axialMass p s * ν (ball 0 s)) ≤
        rankLaw μ (thinCylinder e 0 (1/2) s) ∧
      rankLaw μ (thinCylinder e (1/8) (3/8) (s/2)) ≤
        c * (ENNReal.ofReal ((1/8:ℝ)^p) * ν (ball 0 s)) := by
  intro p
  have hp : p ≤ 0 := by
    have : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    unfold p
    linarith
  obtain ⟨c,hc,hf,h⟩ := thin_cylinder_integral μ ν e hu
  refine ⟨c,hc,hf,?_⟩
  rintro s ⟨hs,hs'⟩
  constructor
  · have hsub : thinCylinder e s (1/2) s ⊆ thinCylinder e 0 (1/2) s := by
      apply image_mono
      exact Set.prod_mono (Ioo_subset_Ioo_left hs.le) (Subset.refl _)
    apply le_trans _ (measure_mono hsub)
    rw [h _ _ _ hs.le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    unfold axialMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_mul_const' _ _ measure_ball_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo ?_
    intro t ht
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball ?_
    intro z hz
    have ht0 := hs.trans ht.1
    have hh : 0 < ‖e (t,z)‖ := (lt_of_lt_of_le ht0 (le_trans (le_abs_self _) (hl _ _)))
    have hh' : ‖e (t,z)‖ ≤ 2*t := by
      apply (hu _ _).trans
      rw [abs_of_pos ht0]
      linarith [mem_ball_zero_iff.mp hz,ht.1]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) ht0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hh hh' hp)
  · rw [h _ _ _ (by norm_num) (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    let A := ENNReal.ofReal ((1/8:ℝ)^p) * ν (ball 0 s)
    calc
      _ ≤ ∫⁻ _t in Ioo (1/8:ℝ) (3/8), A := by
        refine setLIntegral_mono' measurableSet_Ioo ?_
        intro t ht
        unfold A
        rw [← setLIntegral_const]
        refine le_trans ?_ (lintegral_mono_set (ball_subset_ball (half_le_self hs.le)))
        refine setLIntegral_mono' measurableSet_ball ?_
        intro z _
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num)
          (ht.1.le.trans ((le_abs_self _).trans (hl _ _))) hp)
      _ ≤ A := by
        rw [setLIntegral_const,Real.volume_Ioo]
        apply mul_le_of_le_one_right zero_le
        rw [ENNReal.ofReal_le_one]
        norm_num

end P21481
