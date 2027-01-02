import P21481.MedianTangentForward
import P21481.MedianTangentConverse
import P21481.MedianConditionalLimit
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


/-- Both directions and the geometric and probabilistic conclusions of the tangent theorem. -/
theorem median_tangent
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
    {b : ℝ} (hb' : 0 < b)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient u 0
    let W := MedianWeakStar μ X p m b (fun i => (a i)^((d:ℝ)⁻¹)) l
    let Q := TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l
    (W ↔ Q) ∧ ((W ∨ Q) →
      m ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      Tendsto (fun i => hausdorffDist
        ((fun y => ((a i)^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
          slopeRegion (slopes (ball 0 1) u) (a i)) (closedBall 0 R)) l (𝓝 0) ∧
      ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
        Tendsto (fun i => ∫ y, g y ∂medianConditional d u ((rankLaw μ).map (gradient u)) (a i)) l
          (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R)))) := by
  intro R m W Q
  have hq : W → Q := median_tangent_forward dir cmp reg sch modulus spec ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb rock hd he hb' ha
  have hw : Q → W := fun h =>
    (median_tangent_converse hd he hc hp hn hlaw ho hx hfull hb rock ha hb' h).2
  refine ⟨⟨hq,hw⟩,?_⟩
  intro h
  have hl : Q := h.elim hq id
  have hω : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨hi,hf,hh⟩ := median_tangent_geometry hd he hc hlaw ho hx hfull hb rock ha hr hl
  have hac : (rankLaw μ).map (gradient u) ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨hi,hf,hh,fun g hg _ hC => median_conditional_limit he hc rfl hac ha hr hl g hg hC⟩

/-- A relative Lebesgue value gives all conclusions along the full positive limit. -/
theorem median_tangent_relative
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
    {b : ℝ} (hb' : 0 < b)
    (hv : RelativeLebesgueValue μ X p (gradient u 0) b) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient u 0
    TendstoLocallyUniformly (medianZoom d u) (medianProfile d R) (𝓝[>] 0) ∧
    m ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
    Tendsto (fun a : ℝ => hausdorffDist
      ((fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
        slopeRegion (slopes (ball 0 1) u) a) (closedBall 0 R)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
      Tendsto (fun a => ∫ y, g y ∂medianConditional d u ((rankLaw μ).map (gradient u)) a)
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R))) := by
  have h := median_tangent dir cmp reg sch modulus spec ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb rock hd he hb'
    (a:=id) (l:=𝓝[>] (0:ℝ)) tendsto_id
  have hw := median_relative_full_scale ho hp hz hb hv (show 0 < d by omega)
  exact ⟨h.1.mp hw,h.2 (Or.inl hw)⟩
end P21481
