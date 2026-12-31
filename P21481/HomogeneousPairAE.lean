import P21481.SupportDiffDirection
import P21481.GaugeDiffPower
import P21481.TransportPairRegular
import P21481.HomogeneousPair
import P21481.GaugePosOnRay
import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

open MeasureTheory
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem homogeneous_pair_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    ∀ᵐ y ∂μ.withDensity w,
      let r := ‖gradient G y‖
      let θ := r⁻¹ • gradient G y
      let h := bodyGain K θ 0
      let ρ := gauge (K:Set E) y
      0 < r ∧ ‖θ‖ = 1 ∧ 0 < ρ ∧ 0 < h ∧
      y = ρ • gradient (fun u => bodyGain K u 0) θ ∧
      r = (d+1:ℝ) * ρ^d / h ∧ gradient (gauge (K:Set E)) y = h⁻¹ • θ := by
  filter_upwards [transport_pair_regular μ ho hc hw hm (support_convex_univ K)]
    with y hy
  obtain ⟨hy,hny,hdy,hx,hs⟩ := hy
  have ht := gauge_pos_on_ray K.isCompact hny (interior_subset
    (s := {w : E | ∃ t : ℝ, 0 < t ∧ w ∈ t • (K:Set E)}) (hd ▸ hy))
  have hr := norm_pos_iff.mpr hx
  refine ⟨hr,?_,ht,homogeneous_pair K ho hd hg he hr hy ht ?_
    (support_diff_direction K hr hs) (gauge_diff_from_power ho hg hy ht hdy)⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  · rw [smul_inv_smul₀ hr.ne']
    exact gradient_slope ho hc hy hdy

end P21481
