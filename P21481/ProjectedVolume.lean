import P21481.AxisStretch
import P21481.RadialBounds
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem projected_volume (K : Submodule ℝ E) {S : Set E} {M t : ℝ} (ht : 0 < t)
    (h : ∀ y ∈ S, ‖y‖ ≤ M ∧ ‖K.orthogonalProjectionOnto y‖ ≤ t) :
    μ S ≠ ⊤ ∧ μ.real S ≤ μ.real (closedBall (0:E) (M+1)) * t ^ Module.finrank ℝ K := by
  have hf : μ S ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono (show S ⊆ closedBall (0:E) M from fun y hy => by simpa using (h y hy).1))
  have hs : axisStretch K (t⁻¹+1) '' S ⊆ closedBall (0:E) (M+1) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [mem_closedBall,dist_zero_right,axisStretch_apply,add_sub_cancel_right]
    refine (norm_add_le _ _).trans (add_le_add (h y hy).1 ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using (h y hy).2)
  have hh := measureReal_mono (μ:=μ) hs measure_closedBall_lt_top.ne
  rw [measureReal_def,μ.addHaar_image_linearMap,axisStretch_det,
    abs_of_pos (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  refine ⟨hf,?_⟩
  have he := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ t⁻¹) (le_add_of_nonneg_right zero_le_one)
      (Module.finrank ℝ K)) ENNReal.toReal_nonneg).trans hh
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at he
  exact he
end P21481
