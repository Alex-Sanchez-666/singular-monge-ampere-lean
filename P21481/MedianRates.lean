import P21481.GradientTransport
import P21481.MedianScale
import P21481.NormalCollapse
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [Nontrivial E] {d : ℕ} [NeZero d] {X : Set E} {p : E → ℝ}

theorem median_scale_local_density (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    {O : Set E} (hO : IsOpen O) (hK : slopes (ball 0 1) u 0 ⊆ O)
    {c C : ℝ} (hc0 : 0 < c) (hcC : c ≤ C)
    (hb : ∀ᵐ y ∂μ, y ∈ O → c ≤ p y ∧ p y ≤ C) :
    ComparableMA μ (ball 0 1) u ∧ MedianScale u d := by
  have hac : (rankLaw μ).map (gradient u) ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hma := local_transport_comparison hc (gradient_measurable u) hac
    (gradient_selection μ hc) (density_near_median hlaw hO hK hc0 hcC hb)
  exact ⟨hma,median_scale_of_comparison hd he hc hma⟩

theorem median_scale_convex_support (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hX : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    ComparableMA μ (ball 0 1) u ∧ MedianScale u d ∧
      gradient u 0 ∈ closure X ∧
      slopes (ball 0 1) u 0 = {gradient u 0} ∧
      ∀ x ∈ ball (0:E) 1, x ∈ outerNormals X (gradient u 0) →
        gradient u 0 ∈ slopes (ball 0 1) u x := by
  have hQ := gradient_measurable u
  have hs := gradient_selection μ hc
  have hma := convex_transport_comparison hc hQ hs hlaw hX hfull hb
  have hcl {x : E} (hx : x ∈ ball (0:E) 1) := slopes_in_closure hc (dense_slopes_of_law hQ hs hfull) hX hx
  obtain ⟨m,hm,hder⟩ := central_differentiability isOpen_ball hc hma
  have hm' : m ∈ slopes (ball 0 1) u 0 := by simp [hm]
  have h0 : (0:E) ∈ ball (0:E) 1 := mem_ball_self one_pos
  rw [gradient_eq_slope isOpen_ball h0 hder.differentiableAt hm']
  exact ⟨hma,median_scale_of_comparison hd he hc hma,hcl h0 hm',hm,
    fun _ hx h => normal_collapse hc (fun _ hz => hcl hz) hm' hx h⟩
end P21481
