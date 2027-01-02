import P21481.MedianTangent
import P21481.OscillationLocal
import P21481.OscillationSelect
import P21481.OscillationTests
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


/-- Vanishing lower mean oscillation at the median suffices for the full rank ball. -/
theorem median_oscillation
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hosc : liminf (fun r => ⨅ b : ℝ, medianMeanError μ X p (gradient u 0) b r)
      (𝓝[>] 0) = 0) :
    gradient (dualBall u) '' X = ball (0:E) 1 := by
  let m := gradient u 0
  obtain ⟨c,C,hc',hC,h⟩ := hb (‖m‖+1) (by positivity)
  have hl (r : ℝ) (hr : r < 1) := oscillation_local ho hp hc' hC h hr
  have hpos (a r : ℝ) : 0 ≤ medianMeanError μ X p m a r :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg
  obtain ⟨b,hb',he'⟩ := oscillation_select hc' hC hpos (fun r hr => (hl r hr).2) hosc
  obtain ⟨s,hs,hw⟩ := oscillation_tests ho hp hz hb (fun r hr => (hl r hr).1 b) he'
  let a := fun n => s n ^ d
  have hd' : 0 < d := by omega
  have ha : Tendsto a atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [a,hd'.ne'] using (tendsto_nhds_of_tendsto_nhdsWithin hs).pow d
    filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn'
    exact pow_pos (show 0 < s n from hn') d
  have hw' : MedianWeakStar μ X p m b (fun i => (a i)^((d:ℝ)⁻¹)) atTop := by
    intro f hf hk
    apply (hw f hf hk).congr'
    filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn'
    unfold a
    rw [Real.pow_rpow_inv_natCast (show 0 < s n from hn').le hd'.ne']
  have ht := median_tangent dir cmp reg sch modulus spec ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb rock hd he hb' ha
  exact (ht.2 (Or.inl hw')).2.1
end P21481
