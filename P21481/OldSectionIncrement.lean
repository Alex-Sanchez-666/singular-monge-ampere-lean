import P21481.CutHomogeneous
import P21481.SupportIncrementRay
import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem old_section_increment (μ α : Measure E) (B : ℝ → NonemptyCompacts E)
    (G : E → E) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hc : ∀ θ, ConcaveOn ℝ (Ioi 0) (fun v => bodyGain (B v) θ 0))
    (hcut : ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B s : Set E), f (G y) ∂μ) = cutIntegral α (supportRadius B s) f)
    (hm : μ (B s : Set E) = ∫⁻ θ, supportRadius B s θ ∂α)
    (hf : μ (B s : Set E) ≠ ∞) :
    (∫⁻ y in (B s : Set E),
      ENNReal.ofReal (bodyGain (B t) (G y) 0 - bodyGain (B s) (G y) 0) ∂μ) ≤
      ENNReal.ofReal ((t-s)/2) * μ (B s : Set E) := by
  let f := fun x => bodyGain (B t) x 0 - bodyGain (B s) x 0
  have fh (θ : E) (r : ℝ) (hr : 0 < r) : f (r • θ) = r * f θ := by
    unfold f
    rw [bodyGain_radial _ _ hr.le,bodyGain_radial _ _ hr.le,sub_zero,sub_zero,mul_sub]
  have fm : Measurable f := (bodyGain_rank_continuous _ _).measurable.sub
    (bodyGain_rank_continuous _ _).measurable
  rw [hcut _ fm.ennreal_ofReal,cut_homogeneous α _ f fh,hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  rw [hm] at hf
  filter_upwards [ae_lt_top (supportRadius_measurable B hc hs) hf] with θ hθ
  exact support_increment_ray B θ (hc θ) hs hst hθ.ne

end P21481
