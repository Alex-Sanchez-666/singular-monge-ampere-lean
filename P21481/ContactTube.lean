import P21481.AxisStretch
import P21481.RadialBounds
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def contactTube (K : Submodule ℝ E) (θ : E) (b R : ℝ) : Set E :=
  (fun x => x + -((2*R) • θ)) ⁻¹' (axisStretch K (R+1) '' closedBall (0:E) b)

omit [MeasurableSpace E] [BorelSpace E] in
theorem contactTube_compact (K : Submodule ℝ E) (θ : E) (b R : ℝ) :
    IsCompact (contactTube K θ b R) := by
  have he : contactTube K θ b R =
      (fun x => x + (2*R) • θ) '' (axisStretch K (R+1) '' closedBall (0:E) b) := by
    ext x
    constructor
    · intro h
      exact ⟨_,h,by simp⟩
    rintro ⟨w,hw,rfl⟩
    simpa [contactTube] using hw
  rw [he]
  exact ((isCompact_closedBall _ _).image
    (axisStretch K (R+1)).continuous_of_finiteDimensional).image (continuous_id.add continuous_const)

theorem contactTube_volume (K : Submodule ℝ E) (θ : E) (b : ℝ) {R : ℝ} (hR : 0 < R) :
    μ.real (closedBall (0:E) b) * R ^ Module.finrank ℝ K ≤ μ.real (contactTube K θ b R) := by
  rw [contactTube,measureReal_def,measureReal_def,measure_preimage_add_right,
    μ.addHaar_image_linearMap,axisStretch_det,abs_of_pos (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hR.le (le_add_of_nonneg_right zero_le_one) _) ENNReal.toReal_nonneg

omit [MeasurableSpace E] [BorelSpace E] in
theorem contactTube_coordinates {K : Submodule ℝ E} {θ x : E} {b R : ℝ}
    (hx : x ∈ contactTube K θ b R) :
    ∃ z ∈ closedBall (0:E) b, ∃ v : K, ‖v‖ ≤ b ∧ x = z+(2*R) • θ+R • (v:E) := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨z,hz,K.orthogonalProjectionOnto z,
    (K.norm_orthogonalProjectionOnto_apply_le z).trans (by simpa using hz),?_⟩
  rw [axisStretch_apply,add_sub_cancel_right] at he
  change z + R • (K.orthogonalProjectionOnto z : E) = x + -((2*R) • θ) at he
  rw [add_right_comm,he]
  simp
end P21481
