import P21481.MedianSpherical
import P21481.RankPotentialLaw
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_tangent_from_law
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    {p : E → ℝ} {X : Set E} (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient (rankPotential μ P) 0
    let W := MedianWeakStar μ X p m b (fun i => (a i)^((d:ℝ)⁻¹)) l
    let Q := TendstoLocallyUniformly (fun i => medianZoom d (rankPotential μ P) (a i)) (medianProfile d R) l
    (W ↔ Q) ∧ ((W ∨ Q) →
      m ∈ X ∧ gradient (dualBall (rankPotential μ P)) '' X = ball (0:E) 1 ∧
      Tendsto (fun i => hausdorffDist
        ((fun y => ((a i)^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
          slopeRegion (slopes (ball 0 1) (rankPotential μ P)) (a i)) (closedBall 0 R)) l (𝓝 0) ∧
      ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
        Tendsto (fun i => ∫ y, g y ∂medianConditional d (rankPotential μ P) (P) (a i)) l
          (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R)))) := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  simpa only [heq] using median_tangent_spherical dir reg sch modulus be bl hc (heq.trans hlaw) hx (by rw [heq]; exact hfull) hp hn ho hz hb hd he hb' ha

theorem median_tangent_relative_from_law
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    {p : E → ℝ} {X : Set E} (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b)
    (hv : RelativeLebesgueValue μ X p (gradient (rankPotential μ P) 0) b) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient (rankPotential μ P) 0
    TendstoLocallyUniformly (medianZoom d (rankPotential μ P)) (medianProfile d R) (𝓝[>] 0) ∧
    m ∈ X ∧ gradient (dualBall (rankPotential μ P)) '' X = ball (0:E) 1 ∧
    Tendsto (fun a : ℝ => hausdorffDist
      ((fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
        slopeRegion (slopes (ball 0 1) (rankPotential μ P)) a) (closedBall 0 R)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
      Tendsto (fun a => ∫ y, g y ∂medianConditional d (rankPotential μ P) (P) a)
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R))) := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  simpa only [heq] using median_tangent_relative_spherical dir reg sch modulus be bl hc (heq.trans hlaw) hx (by rw [heq]; exact hfull) hp hn ho hz hb hd he hb' hv

theorem median_oscillation_from_law
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    {p : E → ℝ} {X : Set E} (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hosc : liminf (fun r => ⨅ b : ℝ, medianMeanError μ X p (gradient (rankPotential μ P) 0) b r)
      (𝓝[>] 0) = 0) :
    gradient (dualBall (rankPotential μ P)) '' X = ball (0:E) 1 := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact median_oscillation_spherical dir reg sch modulus be bl hc (heq.trans hlaw) hx (by rw [heq]; exact hfull) hp hn ho hz hb hd he hosc

theorem median_contrast_from_law
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let ω := μ.real (ball (0:E) 1)
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ (P : Measure E) [IsProbabilityMeasure P] (p : E → ℝ) (X : Set E),
      P = μ.withDensity (fun y => ENNReal.ofReal (p y)) →
      IsOpen X → Convex ℝ X → (∀ᵐ y ∂P, y ∈ X) →
      AEMeasurable p μ → (∀ᵐ y ∂μ, 0 ≤ p y) →
      (∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) →
      ∀ V ∈ 𝓝 (gradient (rankPotential μ P) 0), ∀ b > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) e,
      (∀ᵐ y ∂μ, y ∈ X ∩ V → 1-δ ≤ p y / b ∧ p y / b ≤ 1+δ) →
      gradient (rankPotential μ P) 0 ∈ X ∧ gradient (dualBall (rankPotential μ P)) '' X = ball (0:E) 1 ∧
      limsup (fun a : ℝ => sSup ((fun x => ‖((b*ω/a)^((d:ℝ)⁻¹)) •
        (gradient (rankPotential μ P) (a • x) - gradient (rankPotential μ P) 0) - x‖) '' sphere (0:E) 1)) (𝓝[>] 0) ≤ C*δ := by
  obtain ⟨e,he,C,hC,H⟩ := median_contrast_spherical dir reg sch modulus be bl hd
  refine ⟨e,he,C,hC,?_⟩
  intro P hP p X hlaw ho hx hfull
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact H _ p X hc (heq.trans hlaw) ho hx (by rw [heq]; exact hfull)

end P21481
