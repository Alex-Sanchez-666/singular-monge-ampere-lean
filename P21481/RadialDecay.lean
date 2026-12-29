import P21481.AxisStretch
import P21481.RadialBounds
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E]
theorem radial_decay_lower {D : ℝ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ A : Set E, MeasurableSet A →
      (∀ x ∈ A, ‖x‖ ≤ D*R) →
      ENNReal.ofReal (c / R ^ (Module.finrank ℝ E - 1)) * μ A ≤ singularRadialMeasure μ A := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let m := ((d:ℝ) * μ.real (ball (0:E) 1))⁻¹
  have hm : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hp : 0 < m := inv_pos.mpr (mul_pos (by linarith) hm)
  refine ⟨m / D^(d-1),by positivity,?_⟩
  intro R hR A hA hs
  rw [singularRadialMeasure,withDensity_apply _ hA,← setLIntegral_const]
  apply lintegral_mono_ae
  have hn : ∀ᵐ z ∂μ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hn] with z hz hz0
  apply ENNReal.ofReal_le_ofReal
  have ht := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0) (hs z hz) (sub_nonpos.mpr hd')
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hp.le)
  have hh : 1-(d:ℝ) = -((d-1:ℕ):ℝ) := by rw [Nat.cast_sub hd]; push_cast; ring
  rw [hh,Real.rpow_neg (by positivity),Real.rpow_natCast,mul_pow,← div_eq_mul_inv]
  change m / D^(d-1) / R^(d-1) ≤ _
  exact le_of_eq (by ring)
end P21481
