import P21481.PlateauRadius
import P21481.ReferenceAngular
import P21481.BallDifferentiable
import P21481.BallSupport
import P21481.LimitGradientLaw
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem scalar_section_radius (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → E → ℝ) (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v))) (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ (singularRadialMeasure μ))
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {r : ℝ} (hr : 0 < r)
    (h : ∀ v > 0, (B v : Set E) = closedBall 0 (r * v ^ ((Module.finrank ℝ E:ℝ)+1)⁻¹)) :
    r = (((Module.finrank ℝ E:ℝ)+1) / μ.real (ball (0:E) 1)) ^ ((Module.finrank ℝ E:ℝ)+1)⁻¹ := by
  obtain ⟨α,hα⟩ := reference_angular μ hd
  have hi : (interior (B 1 : Set E)).Nonempty := by
    rw [h 1 one_pos,Real.one_rpow,mul_one]
    exact ⟨0,ball_subset_interior_closedBall (mem_ball_self hr)⟩
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  have hp : 0 < β := by unfold β; positivity
  have hg : 0 ≤ 1-β := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  have he : (1 + 2*(Module.finrank ℝ E:ℝ))*β = 1 + (1-β) := by
    unfold β
    field_simp
    ring
  exact plateau_radius μ B (by omega) hr h
    (limit_gradient_law u hn h0 hb A B ha hA hα μ ht hc σ hs hσ hp rfl hg he hi)

end P21481
