import P21481.TangentScale
open Set Metric
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem median_slope_preimage (D : Set E) (u : E → ℝ) (m : E) {s : ℝ} (hs : 0 < s)
    (d : ℕ) (A : Set E) :
    slopeImage (tangentDomain d s D) (tangentScale d s (normalized u m)) A =
      (fun y => m+s • y) ⁻¹' slopeImage D u ((s^d) • A) := by
  ext y
  rw [mem_preimage,add_comm]
  change _ ↔ s • y ∈ (fun z => z+m) ⁻¹' slopeImage D u ((s^d) • A)
  rw [← slopeImage_normalized,← tangent_slope_image hs]
  constructor
  · exact fun h => smul_mem_smul_set h
  rintro ⟨z,hz,he⟩
  have h : z = y := by simpa only [inv_smul_smul₀ hs.ne'] using congrArg (fun w : E => s⁻¹ • w) he
  exact h ▸ hz
end P21481
