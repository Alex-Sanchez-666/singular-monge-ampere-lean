import P21481.ThinCoords

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem thin_half_image (e : (ℝ × F) ≃L[ℝ] E) (s : ℝ) :
    (fun x => (1/2:ℝ) • (x + e (1/4,0))) '' thinCylinder e 0 (1/2) s =
      thinCylinder e (1/8) (3/8) (s/2) := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩,rfl⟩
    refine ⟨(1/2:ℝ) • ((t,z) + ((1/4:ℝ),(0:F))), ⟨?_,?_⟩, by rw [map_smul,map_add]⟩
    · change (1/8:ℝ) < 1/2*(t+1/4) ∧ 1/2*(t+1/4) < 3/8
      change t ∈ Ioo (0:ℝ) (1/2) at ht
      constructor <;> linarith [ht.1,ht.2]
    · change (1/2:ℝ) • (z+0) ∈ ball (0:F) (s/2)
      rw [add_zero,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.mp (show z ∈ ball (0:F) s from hz)]
  · rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    let w := (2:ℝ) • (t,z) - ((1/4:ℝ),(0:F))
    refine ⟨e w,⟨w,⟨?_,?_⟩,rfl⟩,?_⟩
    · change (0:ℝ) < 2*t-1/4 ∧ 2*t-1/4 < 1/2
      change t ∈ Ioo (1/8:ℝ) (3/8) at ht
      constructor <;> linarith [ht.1,ht.2]
    · change (2:ℝ) • z - 0 ∈ ball (0:F) s
      rw [sub_zero,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.mp (show z ∈ ball (0:F) (s/2) from hz)]
    · dsimp only [w]
      rw [map_sub,sub_add_cancel,map_smul,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]

end P21481
