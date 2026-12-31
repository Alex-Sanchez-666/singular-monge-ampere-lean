import P21481.SectionFunctionalBounds
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem limit_functional_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (β : ℝ) {γ : ℝ} (hg : 0 ≤ γ) {v : ℝ} (hv : 0 < v) :
    (1+γ) * (1/2:ℝ)^(Module.finrank ℝ E+1) * (μ.real (B v : Set E) / v^γ) ≤
      limitFunctional μ α B β γ v ∧
    limitFunctional μ α B β γ v ≤ (1+γ) * (1+1/β^2) * (μ.real (B v : Set E) / v^γ) := by
  have ht := normalized_functional_limit μ hn h0 hc hb A B ha hA hs h hσ β γ hv
  have hm : Tendsto (fun i => μ.real (A i v : Set E) / v^γ) atTop
      (𝓝 (μ.real (B v : Set E) / v^γ)) := by
    have he := section_volume_limit μ hn hb hv (fun i => ha i v hv) (hA v hv)
    simp only [measureReal_def,fun i => ha i v hv]
    exact ((ENNReal.tendsto_toReal ((B v).isCompact.measure_lt_top (μ := μ)).ne).comp he).div_const _
  have hi (i : ℕ) := section_functional_bounds μ (hn i) hv (ha i v hv) (hσ i) β hg
  exact ⟨le_of_tendsto_of_tendsto (hm.const_mul _) ht (Eventually.of_forall fun i => (hi i).1),
    le_of_tendsto_of_tendsto ht (hm.const_mul _) (Eventually.of_forall fun i => (hi i).2)⟩

end P21481
