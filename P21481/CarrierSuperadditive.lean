import P21481.CarrierTranslation
import P21481.CarrierConjugate
import P21481.SlopesDenseCarrier
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem carrier_superadditive {H : E → ℝ} (hc : ConvexOn ℝ univ H)
    (h0 : H 0 = 0) (hn : ∀ x, 0 ≤ H x) (V : Submodule ℝ E)
    (hp : 0 < μ (slopeImage univ H univ))
    (hz : μ (slopeImage univ H (V : Set E)ᶜ) = 0)
    (hf : FiniteConjugate (V : Set E) H)
    (hs : ∀ z ∈ Vᗮ, ∀ t : ℝ, 0 < t → H (t • z) ≤ t * H z)
    {x z : E} (hx : x ∈ V) (hzz : z ∈ Vᗮ) :
    H x + H z ≤ H (x+z) := by
  obtain ⟨q,hq⟩ := slopes_nonempty isOpen_univ hc (mem_univ x)
  obtain ⟨p,hp'⟩ := slopes_nonempty isOpen_univ hc (mem_univ z)
  have hmem : p ∈ dualEffective H := ⟨max (‖z‖*‖p‖) 1,one_pos.trans_le (le_max_right _ _),
    sectionAt_mono (le_max_left _ _) (slope_mem_section hp' (hn z))⟩
  let r := p + V.starProjection (q-p)
  have hr : r ∈ closure (dualEffective H) :=
    carrier_translation hc h0 hn V hf hs hmem (V.starProjection_apply_mem _)
  have he (y : E) (hy : y ∈ V) : ⟪y,r⟫ = ⟪y,q⟫ := by
    unfold r
    rw [inner_add_right,← V.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.mpr hy,inner_sub_right]
    ring
  have hzr : ⟪z,r⟫ = ⟪p,z⟫ := by
    have ho : ⟪V.starProjection (q-p),z⟫ = 0 :=
      (V.mem_orthogonal _).mp hzz _ (V.starProjection_apply_mem _)
    unfold r
    rw [real_inner_comm _ z,inner_add_left,ho,add_zero]
  have hbound := carrier_conjugate_bound V hf (slopes_dense_on_carrier μ hc h0 hn V hp hz hr)
    (x+z)
  rw [carrier_support_value V hf hx hq he,inner_add_left,hzr] at hbound
  have h := hp' 0 (mem_univ _)
  rw [zero_sub,inner_neg_right,h0] at h
  linarith

end P21481
