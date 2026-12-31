import P21481.LargeHeightBall
import P21481.TwoVolumeBounds
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]



omit [FiniteDimensional ℝ E] in
theorem large_cut_integral {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞)
    (f : E → ℝ≥0∞) (hf : Measurable f) (M : ℝ)
    (hr : ∀ᵐ θ ∂α, M < (R θ).toReal) :
    (∫⁻ x in ball (0:E) M, f x ∂ρ) ≤ cutIntegral α R f ∧
    cutIntegral α R f ≤ ∫⁻ x, f x ∂ρ := by
  rw [← lintegral_indicator measurableSet_ball,h.2.2.2 _ (hf.indicator measurableSet_ball),
    h.2.2.2 _ hf,cutIntegral]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [angular_unit_ae h,hr] with θ hθ hR
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    by_cases hm : r • θ ∈ ball (0:E) M
    · have hp : 0 < r := hr'
      have ht := mem_ball_zero_iff.mp hm
      rw [norm_smul,hθ,mul_one,Real.norm_of_nonneg hp.le] at ht
      have hs : ENNReal.ofReal r < R θ :=
        ((ENNReal.ofReal_lt_ofReal_iff (hp.trans (ht.trans hR))).mpr (ht.trans hR)).trans_le
          ENNReal.ofReal_toReal_le
      rw [indicator_of_mem hm,indicator_of_mem (show r ∈ {t : ℝ | ENNReal.ofReal t < R θ} from hs)]
    rw [indicator_of_notMem hm]
    exact zero_le
  apply lintegral_mono
  intro θ
  apply lintegral_mono
  intro r
  simp only [Set.indicator]
  split <;> simp

end P21481
