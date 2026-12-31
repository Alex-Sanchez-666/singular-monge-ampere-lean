import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_preimage (μ : Measure E) [μ.IsAddHaarMeasure]
    (R : E →ₗ[ℝ] E) (hr : ∀ x, ‖R x‖ = ‖x‖) (S : Set E) :
    μ (R ⁻¹' S) = μ S := by
  have hi : Function.Injective R := by
    intro x y h
    have he := hr (x-y)
    rw [map_sub,h,sub_self,norm_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)
  let F := LinearEquiv.ofBijective R ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hd : LinearMap.det R ≠ 0 := (LinearEquiv.isUnit_det' F).ne_zero
  let B := ball (0:E) 1
  have hb : R ⁻¹' B = B := by ext x; simp [B,mem_ball,hr]
  have hf : μ B ≠ ∞ := measure_ball_ne_top
  have hp : μ B ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have he := μ.addHaar_preimage_linearMap hd B
  rw [hb] at he
  have hc : ENNReal.ofReal |(LinearMap.det R)⁻¹| = 1 := by
    apply (ENNReal.mul_left_inj hp hf).mp
    rw [one_mul]
    exact he.symm
  rw [μ.addHaar_preimage_linearMap hd,hc,one_mul]

end P21481
