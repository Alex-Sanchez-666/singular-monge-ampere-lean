import P21481.ConvexMedian
import P21481.LongAxes
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

def MedianScale (u : E → ℝ) (d : ℕ) : Prop :=
  (∃ m : E, slopes (ball 0 1) u 0 = {m}) ∧
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    a*r^(1/(d:ℝ)) ≤ diam (slopeRegion (slopes (ball 0 1) u) r) ∧
    diam (slopeRegion (slopes (ball 0 1) u) r) ≤ b*r^(1/(d:ℝ))

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_scale_of_comparison {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (he : Module.finrank ℝ E = d) (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hma : ComparableMA μ (ball 0 1) u) : MedianScale u d := by
  obtain ⟨_,_,a,b,_,ha,hb,_,_,h⟩ :=
    local_regularity μ hd he _ u isOpen_ball (mem_ball_self one_pos) hc hma
  exact ⟨(central_differentiability isOpen_ball hc hma).imp fun _ H => H.1,a,b,ha,hb,h⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem density_near_median {P : Measure E} {p : E → ℝ}
    (hlaw : P = μ.withDensity (fun x => ENNReal.ofReal (p x)))
    {O : Set E} (hO : IsOpen O) (hK : slopes (ball 0 1) u 0 ⊆ O)
    {c C : ℝ} (hc0 : 0 < c) (hcC : c ≤ C)
    (hb : ∀ᵐ y ∂μ, y ∈ O → c ≤ p y ∧ p y ≤ C) :
    BoundedNearMedian μ P u := by
  refine ⟨O,c,C,hO,hK,hc0,hcC,?_⟩
  intro A hA hsub
  rw [hlaw, withDensity_apply _ hA, ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hb] with y hy hp
    exact ENNReal.ofReal_le_ofReal (hp (hsub hy)).1
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hb] with y hy hp
    exact ENNReal.ofReal_le_ofReal (hp (hsub hy)).2
end P21481
