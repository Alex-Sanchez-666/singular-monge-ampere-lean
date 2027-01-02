import P21481.ExpansionProof
import P21481.BallLemma
import P21481.PlateauLemma
import P21481.PropagationInHeight

section
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ball_lemma_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (bl : ScalarBrascampLieb μ)
    (K : NonemptyCompacts E) (hc : Convex ℝ (K : Set E)) (h0 : 0 ∈ (K : Set E))
    (hi : (interior (K : Set E)).Nonempty)
    {d : ℕ} (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d)
    {w : E → ℝ≥0∞} {c : ℝ≥0∞} (hp : 0 < c) (hfin : c ≠ ∞)
    (hw : ∀ z ∉ interior (gaugeDomain (K : Set E)), w z = 0)
    (hpos : ∀ x ∈ interior (gaugeDomain (K : Set E)), 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ (interior (gaugeDomain (K : Set E))) (fun x => Real.log (w x).toReal))
    (hm : (μ.withDensity w).map (gradient (fun z => gauge (K : Set E) z ^ (d+1))) =
      c • singularRadialMeasure μ) :
    Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K : Set E) = closedBall 0 r := by
  exact ball_lemma μ (alexandrov_expansion_proved μ) bl K hc h0 hi hn hk hp hfin hw hpos hl hm

end P21481
end

section
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem plateau_lemma_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    (K : ℕ → ℝ → NonemptyCompacts E)
    (hK : ∀ i v, 0 < v → (K i v:Set E) = sectionAt univ (f i) (t i * v))
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hg : γ = 1-β)
    (hdy : ∀ n : ℤ, Tendsto (fun i =>
      sectionFunctional μ (ν i) (f i) (K i (2 ^ n)) β γ (t i * 2 ^ n) /
      sectionFunctional μ (ν i) (f i) (K i 1) β γ (t i)) atTop (𝓝 1))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S) :
    let ω := μ.real (ball (0:E) 1)
    let q := (((Module.finrank ℝ E:ℝ)+1) / ω) ^ β
    let U := modelRadial (E := E) (Module.finrank ℝ E) ω
    TendstoLocallyUniformlyOn (fun i v => scaledBody (K i v) (t i ^ β)⁻¹)
      (fun v => compactRound E (q * v ^ β)) atTop (Ioi 0) ∧
    Tendsto (fun i => sectionFunctional μ (ν i) (f i) (K i 1) β γ (t i)) atTop
      (𝓝 (sectionFunctional μ (singularRadialMeasure μ) U (compactRound E q) β γ 1)) ∧
    TendstoLocallyUniformly (fun i x => f i (t i ^ γ • x) / t i) U atTop := by
  exact plateau_lemma μ (fun _ => alexandrov_expansion_proved Measure.addHaar) bl bm hd f t ht hc hn h0 ν hν K hK hβ hg hdy he hmass

end P21481
end

section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem propagation_in_height_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {δ : ℝ} (hdp : 0 < δ) (hds : δ < 1/2) :
    ∃ A > (1:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, ∃ ε₀ > (0:ℝ),
      ∀ u : EntirePotential μ, ∀ ε ≤ ε₀, u.Pinched ε → ∀ t > 0,
        (u.P t ≤ (1-δ)*radialFunctional μ → u.P (A*t) ≤ (1-q)*u.P t) ∧
        ((1+δ)*radialFunctional μ ≤ u.P t → (1+q)*u.P t ≤ u.P (t/A)) := by
  exact propagation_in_height μ (fun _ => alexandrov_expansion_proved Measure.addHaar) bl bm hd hdp hds

end P21481
end
