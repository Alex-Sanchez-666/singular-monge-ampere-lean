import P21481.CutIntegralNorm
import P21481.CutoffSectionPush
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_second_moment [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {G : E → E} (hg : Measurable G)
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hu : (μ.restrict (B v : Set E)).map G ≤ ρ.restrict (emptySlopeRegion u v)ᶜ)
    (hl : ∀ w > v, ρ.restrict (fullSlopeRegion u w) ≤ (μ.restrict (B w : Set E)).map G) :
    (∫⁻ θ, supportRadius B v θ ^ 2 ∂α) =
      (∫⁻ y in (B v : Set E), ENNReal.ofReal ‖G y‖ ∂μ) * 2 := by
  have htst := (cutoff_section_push u hn h0 hb A B ha hA h μ hg hv ht hu hl).1
    (fun x => ENNReal.ofReal ‖x‖) (by fun_prop)
  rw [cutIntegral_norm h] at htst
  rw [htst,ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

end P21481
