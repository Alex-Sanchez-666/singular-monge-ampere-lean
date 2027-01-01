import P21481.QuantitativeCore
import P21481.MarginPower
import P21481.FrameTailNoBall
import P21481.CoreTubeTail
import P21481.FixedLongComponent
import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem short_core_rate (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (V : Submodule ℝ E) {c D ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (ht : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection))
    (hl : ∀ᶠ t in atTop, ∀ i < k, c * diam (sectionAt univ u.f t) ≤ (p t).l i)
    (hr : ∀ᶠ t : ℝ in atTop, (p t).l k / (p t).l 0 ≤ D*t^(-ν)) :
    ∃ α > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ z : Vᗮ,
      closedBall ((L t).symm z) (t^(-α)) ⊆ L t ⁻¹' sectionAt univ u.f (2*t) →
        (z:E) ∈ sectionAt univ u.f t := by
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 < B := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  obtain ⟨δ₀,hδ₀,hcore⟩ := quantitative_core μ hd u hu hB
  obtain ⟨α,hα,hgap⟩ := margin_power d B D hc hν
  refine ⟨α,hα,?_⟩
  filter_upwards [eventually_gt_atTop 0,hl,hr,hgap,
    (tendsto_rpow_neg_atTop hα).eventually (eventually_lt_nhds hδ₀),
    Metric.tendsto_nhds.mp ht _ (by norm_num : (0:ℝ) < 1/2)] with t ht' hlen hratio hg hs hv
  have hcomp : IsCompact (sectionAt univ u.f t) :=
    sectionAt_isCompact one_pos ht'.le (subset_univ _)
      ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have h0 := (p t).pos 0
  refine hcore (t^(-α)) ⟨by positivity,hs⟩ (p t) k hk (c*(p t).l 0) (mul_pos hc h0)
    (fun i hi => (mul_le_mul_of_nonneg_left
      (axis_le_diameter (p t) hcomp.isBounded (hf t ht').1) hc.le).trans (hlen i hi))
    ?_ V hv.le ht' (hf t ht').2
  calc
    _ ≤ 64*B*(D*t^(-ν)*(p t).l 0) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ h0).mp hratio) (by positivity)
    _ = 64*B*(D*t^(-ν))*(p t).l 0 := by ring
    _ ≤ _ := by rw [← mul_assoc _ c]; exact mul_le_mul_of_nonneg_right hg h0.le

end P21481
