import P21481.ProjectedVolume
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem flat_output_volume (K : Submodule ℝ E) (hs : 0 < s)
    (h : ∀ y ∈ X, ‖y-m‖ ≤ r ∧ ‖K.orthogonalProjectionOnto (y-m)‖ ≤ s*r) :
    μ.real X ≤ μ.real (closedBall (0:E) (2*r)) * s ^ Module.finrank ℝ K := by
  let S := (fun x => x + m) ⁻¹' X
  have hb : axisStretch K (s⁻¹+1) '' S ⊆ closedBall (0:E) (2*r) := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := h (x+m) hx
    rw [add_sub_cancel_right] at hh
    rw [mem_closedBall_zero_iff,axisStretch_apply,add_sub_cancel_right,two_mul]
    refine (norm_add_le _ _).trans (add_le_add hh.1 ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹)]
    exact (inv_mul_le_iff₀ hs).mpr hh.2
  have hh := measureReal_mono (μ:=μ) hb measure_closedBall_lt_top.ne
  rw [measureReal_def,μ.addHaar_image_linearMap,axisStretch_det,
    abs_of_pos (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    show μ S = μ X from measure_preimage_add_right μ m X] at hh
  have he := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ s⁻¹) (le_add_of_nonneg_right zero_le_one)
      (Module.finrank ℝ K)) ENNReal.toReal_nonneg).trans hh
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at he
  exact he
end P21481
