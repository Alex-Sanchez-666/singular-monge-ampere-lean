import P21481.TwoAxisGain
import P21481.FarRankOfPair
import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem gain_ball_threshold (hd : Module.finrank ℝ E = d) {M : ℝ} (hM : 0 < M) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) δ₀,
      M < ((2:ℝ)^(1-(d:ℝ))/δ^(d+2)/(8/δ)) * μ.real (ball 0 (δ/16)) := by
  let C := (2:ℝ)^(1-(d:ℝ))
  let U := μ.real (ball (0:E) 1)
  have hC : 0 < C := by unfold C; positivity
  have hU : 0 < U := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  refine ⟨C*U/(8*32^d)/M,by positivity,?_⟩
  intro δ hδ
  obtain ⟨hp,hl⟩ := hδ
  have hsub : closedBall (0:E) (δ/32) ⊆ ball 0 (δ/16) :=
    closedBall_subset_ball (by linarith)
  have hvol := measureReal_mono (μ:=μ) hsub measure_ball_ne_top
  rw [μ.addHaar_real_closedBall 0 (by positivity),hd] at hvol
  have he : C/δ^(d+2)/(8/δ) * ((δ/32)^d * U) = C*U/(8*32^d)/δ := by
    rw [pow_add,div_pow]
    field_simp
  have hh : M < C*U/(8*32^d)/δ :=
    (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hl)
  rw [← he] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left hvol (by positivity))

end P21481
