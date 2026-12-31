import P21481.SectionPolarLimit
import P21481.IntegratedVolumeBound
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two terms of the polar functional in normalized coordinates. -/
noncomputable def heightValue (β γ v : ℝ) (I P : ℝ≥0∞) : ℝ :=
  (1 + γ) / v ^ γ * (I.toReal / v + P.toReal / β ^ 2)

noncomputable def limitFunctional (μ α : Measure E) (B : ℝ → NonemptyCompacts E)
    (β γ v : ℝ) : ℝ :=
  heightValue β γ v (∫⁻ w in Ioo 0 v, μ (B w : Set E))
    (∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain (B v) θ 0) ∂α)

noncomputable def sectionFunctional (μ σ : Measure E) (u : E → ℝ) (K : NonemptyCompacts E)
    (β γ v : ℝ) : ℝ :=
  heightValue β γ v (∫⁻ w in Ioo 0 v, μ (sectionAt univ u w))
    (σ {x | bodyGain K x 0 < v})

theorem normalized_functional_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (β γ : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun i => sectionFunctional μ (σ i) (u i) (A i v) β γ v) atTop
      (𝓝 (limitFunctional μ α B β γ v)) := by
  have hi := integrated_volume_limit μ hn hb A B ha hA hv
  have hm := section_volume_limit μ hn hb hv (fun i => ha i v hv) (hA v hv)
  obtain ⟨hp,hp'⟩ := section_polar_limit μ hn h0 hc hb hv (fun i => ha i v hv) (hA v hv) hs h hσ
  have hf := (B v).isCompact.measure_lt_top (μ := μ)
  have hu := le_of_tendsto_of_tendsto hi
    (ENNReal.Tendsto.mul_const hm (Or.inr ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun i => integrated_volume_bound μ (u i) (v := v))
  have hif := hu.trans_lt (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)
  have H := (ENNReal.tendsto_toReal hif.ne).comp hi
  have P := (ENNReal.tendsto_toReal (hp'.trans_lt hf).ne).comp hp
  exact (tendsto_const_nhds (x := (1 + γ) / v ^ γ)).mul ((H.div_const v).add (P.div_const (β ^ 2)))

end P21481
