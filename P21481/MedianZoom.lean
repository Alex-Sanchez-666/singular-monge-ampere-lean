import P21481.TangentModel
import P21481.Regions
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def medianZoom [CompleteSpace E] (d : ℕ) (u : E → ℝ) (a : ℝ) (x : E) : E :=
  (a^((d:ℝ)⁻¹))⁻¹ • (gradient u (a • x) - gradient u 0)

noncomputable def medianProfile (d : ℕ) (R : ℝ) (x : E) : E :=
  (R * ‖x‖^((d:ℝ)⁻¹-1)) • x

theorem medianProfile_sphere {d : ℕ} {R : ℝ} {x : E} (hx : ‖x‖ = 1) :
    medianProfile d R x = R • x := by simp [medianProfile,hx]

theorem medianProfile_norm {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) (x : E) :
    ‖medianProfile d R x‖ = R * ‖x‖^((d:ℝ)⁻¹) := by
  by_cases hx : x = 0
  · simp [hx,medianProfile,Real.zero_rpow (by positivity : ((d:ℝ)⁻¹) ≠ 0)]
  have hn := norm_pos_iff.mpr hx
  rw [medianProfile,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc,
    Real.rpow_sub hn,Real.rpow_one,div_mul_cancel₀ _ hn.ne']
end P21481
