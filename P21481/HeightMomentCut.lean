import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_moment_cut (B : ℝ → NonemptyCompacts E) (α : Measure E) {v : ℝ}
    (hz : (0:E) ∈ (B v : Set E)) (hm : Measurable (supportRadius B v))
    (hr : (∫⁻ θ, supportRadius B v θ ∂α) ≠ ∞) :
    heightMoment B α v / 2 =
      (cutIntegral α (supportRadius B v) (fun x => ENNReal.ofReal (bodyGain (B v) x 0))).toReal := by
  let H := fun x => bodyGain (B v) x 0
  let R := supportRadius B v
  have hH (θ : E) : 0 ≤ H θ := (bodyGain_greatest (B v) θ 0).2 ⟨0,hz,by simp⟩
  have he := cut_homogeneous α R H (fun θ r h => by simp only [H,bodyGain_radial _ _ h.le,sub_zero])
  have hg : Measurable (fun θ => ENNReal.ofReal (H θ) * (R θ ^ 2 / 2)) :=
    (bodyGain_rank_continuous (B v) 0).measurable.ennreal_ofReal.mul ((hm.pow_const 2).div_const 2)
  rw [he,← integral_toReal hg.aemeasurable, heightMoment,← integral_div]
  · apply integral_congr_ae
    filter_upwards with θ
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hH θ),ENNReal.toReal_div,
      ENNReal.toReal_pow,ENNReal.toReal_ofNat,mul_div_assoc]
  filter_upwards [ae_lt_top hm hr] with θ hθ
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top
    (ENNReal.pow_ne_top hθ.ne) (by norm_num))).lt_top

end P21481
