import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

theorem two_axis_map (hd : Module.finrank ℝ E = d) (hd' : 2 < d)
    (v : OrthonormalBasis (Fin d) ℝ E) {a : ℝ} (ha : 0 < a) :
    ∃ S : E ≃ₗ[ℝ] E, volumeFactor S = a^(d-2) ∧
      ∀ x, S x = a • x + (1-a) • (longPlane v 2).starProjection x := by
  let K := shortSpace v 2
  have hk : Module.finrank ℝ K = d-2 := by
    have h := K.finrank_add_finrank_orthogonal
    have ht : Module.finrank ℝ Kᗮ = 2 := long_plane_rank v ⟨2,hd'⟩
    omega
  have he : LinearMap.det (axisStretch K a) = a^(d-2) := by rw [axisStretch_det,hk]
  have hp : 0 < LinearMap.det (axisStretch K a) := by rw [he]; positivity
  refine ⟨(axisStretch K a).equivOfDetNeZero hp.ne',(abs_of_pos hp).trans he,?_⟩
  intro x
  change x + (a-1) • K.starProjection x = a • x + (1-a) • Kᗮ.starProjection x
  rw [K.starProjection_orthogonal_val]
  module

end P21481
