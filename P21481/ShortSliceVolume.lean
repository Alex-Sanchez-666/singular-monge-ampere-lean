import P21481.CentralSliceComparison
import P21481.FixedProjectionBall
import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem short_slice_volume [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hk : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (hd : ∀ t > (0:ℝ), 0 < diam (sectionAt univ f t))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    (W : ℝ → Submodule ℝ E) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun t => (W t).starProjection) atTop (𝓝 V.starProjection))
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ f t)) ⊆
      (W t).orthogonalProjectionOnto '' sectionAt univ f t) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      let K := sectionAt univ f t
      let S := κ.real (Vᗮ.subtype ⁻¹' K)
      let Q := volumeFactor (L t) / (diam K)^Module.finrank ℝ V
      A*Q ≤ S ∧ S ≤ B*Q := by
  obtain ⟨A,hA,B,hB,h⟩ := central_slice_comparison μ V κ (half_pos hc)
  have hv : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  let D := 2*(Module.finrank ℝ E:ℝ)
  have hD : 0 < D := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold D
    positivity
  refine ⟨μ.real (ball 0 1)/B,by positivity,
    D^Module.finrank ℝ E * μ.real (ball 0 1)/A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,fixed_projection_ball f hn hk V W hc ht hp] with t ht' hb
  have hz : (0:E) ∈ sectionAt univ f t := by
    intro x _
    rw [inner_zero_left]
    linarith [hn x]
  obtain ⟨hl,hu⟩ := h _ (hk _ ht') (sectionAt_convex _ _ _) hz hb
  obtain ⟨h₁,h₂⟩ := frame_volume_bounds μ (L t) hD (hf t ht').1 (hf t ht').2
  have hpow := pow_pos (hd t ht') (Module.finrank ℝ V)
  dsimp only
  constructor
  · rw [div_mul_div_comm,div_le_iff₀ (mul_pos hB hpow)]
    rw [mul_comm]
    exact (h₁.trans hu).trans (le_of_eq (by ring))
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hA hpow)]
  exact (le_of_eq (by ring)).trans ((hl.trans h₂).trans (le_of_eq (by ring)))

end P21481
