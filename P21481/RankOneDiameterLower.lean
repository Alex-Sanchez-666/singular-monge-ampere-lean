import P21481.DiamVolumeLower
import P21481.SplitSubpowerVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem rank_one_diameter_lower (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, t^(1/2-δ) ≤ diam (sectionAt univ u.f t) := by
  obtain ⟨C,hC,h⟩ := split_subpower_volume hd u hu L a hf p k (by omega) hs hδ
  filter_upwards [h,eventually_gt_atTop 0,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (2*C))] with t ht ht' hc
  rw [hk,pow_one] at ht
  have hp := u.section_diameter_positive le_rfl hu t ht'
  let X := diam (sectionAt univ u.f t)
  have hi : t ≤ 2*(C*t^δ*X)*X :=
    (div_le_iff₀ hp).mp ((u.diam_volume_lower hu ht').trans
      (mul_le_mul_of_nonneg_left ht (by norm_num)))
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) hp.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t^δ)^2)
  calc
    (t^δ)^2 * (t^(1/2-δ))^2 = t := by
      rw [← mul_pow,← Real.rpow_add ht',← Real.rpow_mul_natCast ht'.le,
        show (δ+(1/2-δ)) * ((2:ℕ):ℝ) = 1 by push_cast; ring,Real.rpow_one]
    _ ≤ 2*(C*t^δ*X)*X := hi
    _ = (2*C)*(t^δ*X^2) := by ring
    _ ≤ t^δ*(t^δ*X^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (t^δ)^2 * X^2 := by ring

end P21481
