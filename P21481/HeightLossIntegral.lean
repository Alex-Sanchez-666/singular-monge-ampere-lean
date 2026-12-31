import P21481.AngularLossIntegral
import P21481.WeightedRadiusIntegrable
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def heightRatio (B : ℝ → NonemptyCompacts E) (β v : ℝ) (θ : E) : ℝ :=
  β * bodyGain (B v) θ 0 * (supportRadius B v θ).toReal / v

noncomputable def heightLoss (B : ℝ → NonemptyCompacts E) (β v : ℝ) (θ : E) : ℝ :=
  angularLoss (supportRadius B v θ).toReal (heightRatio B β v θ)

theorem height_loss_integral (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β : ℝ} (hβ : 0 < β) :
    Integrable (heightLoss B β v) α ∧
    0 ≤ (∫ θ, heightLoss B β v θ ∂α) ∧
    ((∫ θ, heightLoss B β v θ ∂α) = 0 ↔ ∀ᵐ θ ∂α, heightRatio B β v θ = 1) := by
  have hp := cutoff_product_ae u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ
  obtain ⟨_,hmass,h2,hf⟩ := cutoff_lemma u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ
  have hm := supportRadius_measurable B (limit_support_concave u hn hb A B ha hA) hv
  have hr := hm.ennreal_toReal
  have hz : Measurable (heightRatio B β v) := by
    unfold heightRatio
    exact ((measurable_const.mul (bodyGain_rank_continuous _ _).measurable).mul hr).div
      measurable_const
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (show (∫⁻ θ, supportRadius B v θ ∂α) ≠ ∞ by rw [← hmass]; exact (B v).isCompact.measure_lt_top.ne)
  have hw := weighted_radius_integrable h (B v) hm (h2.trans_lt hf).ne
  refine angular_loss_integral α hr hz hβ ?_ hi ?_
  · filter_upwards [hp] with θ hθ
    refine ⟨hθ.1,?_⟩
    unfold heightRatio
    rw [le_div_iff₀ hv,mul_assoc]
    exact mul_le_mul_of_nonneg_left hθ.2 hβ.le
  apply (hw.const_mul (β / v)).congr
  filter_upwards with θ
  simp only [heightRatio]
  ring

end P21481
