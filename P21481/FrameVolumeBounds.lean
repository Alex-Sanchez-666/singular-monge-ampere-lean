import P21481.RealPreimageVolume
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem frame_volume_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) {S : Set E} {a : E} {B : ℝ} (hb : 0 < B)
    (hi : closedBall a 1 ⊆ L ⁻¹' S) (ho : L ⁻¹' S ⊆ closedBall 0 B) :
    volumeFactor L * μ.real (ball 0 1) ≤ μ.real S ∧
    μ.real S ≤ volumeFactor L * (B^Module.finrank ℝ E * μ.real (ball 0 1)) := by
  rw [real_preimage_volume μ L S]
  have hl := measureReal_mono (μ:=μ) hi
    ((measure_mono ho).trans_lt measure_closedBall_lt_top).ne
  have hu := measureReal_mono (μ:=μ) ho measure_closedBall_lt_top.ne
  rw [μ.addHaar_real_closedBall a zero_le_one,one_pow,one_mul] at hl
  rw [μ.addHaar_real_closedBall 0 hb.le] at hu
  exact ⟨mul_le_mul_of_nonneg_left hl (volumeFactor_pos L).le,
    mul_le_mul_of_nonneg_left hu (volumeFactor_pos L).le⟩

theorem determinant_of_volume_ratio (μ : Measure E) [μ.IsAddHaarMeasure]
    (L M : E ≃ₗ[ℝ] E) {S J : Set E} {a b : E} {B R : ℝ} (hb : 0 < B) (hr : 0 ≤ R)
    (hi : closedBall a 1 ⊆ L ⁻¹' S) (ho : L ⁻¹' S ⊆ closedBall 0 B)
    (hi' : closedBall b 1 ⊆ M ⁻¹' J) (ho' : M ⁻¹' J ⊆ closedBall 0 B)
    (hg : μ.real J / μ.real S ≤ R) :
    volumeFactor M ≤ B^Module.finrank ℝ E * R * volumeFactor L := by
  have hp : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  obtain ⟨h₁,h₂⟩ := frame_volume_bounds μ L hb hi ho
  have hs := (mul_pos (volumeFactor_pos L) hp).trans_le h₁
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ _ := (frame_volume_bounds μ M hb hi' ho').1
    _ ≤ _ := (div_le_iff₀ hs).mp hg
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hr
    _ = _ := by ring

end P21481
