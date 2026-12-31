import P21481.RadialBounds
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem radial_shell_upper {A : Set E} (hA : MeasurableSet A) {R : ℝ} (hR : 0 < R)
    (hs : ∀ x ∈ A, R ≤ ‖x‖) :
    singularRadialMeasure μ A ≤ ENNReal.ofReal
      ((((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹) /
        R ^ (Module.finrank ℝ E - 1)) * μ A := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [singularRadialMeasure,withDensity_apply _ hA,← setLIntegral_const]
  apply setLIntegral_mono' hA
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.rpow_le_rpow_of_nonpos hR (hs x hx) (sub_nonpos.mpr hd')).trans_eq
  have hh : 1-(d:ℝ) = -((d-1:ℕ):ℝ) := by rw [Nat.cast_sub hd]; push_cast; ring
  rw [hh,Real.rpow_neg hR.le,Real.rpow_natCast]
end P21481
