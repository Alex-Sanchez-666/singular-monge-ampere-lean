import P21481.RangeDimension
import P21481.InverseSlopeScale
import P21481.InvertPowers
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}


theorem inverse_rank_scale {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) (hd3 : d ≤ 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in 𝓝 (gradient u 0),
      a*‖y-gradient u 0‖^d ≤ ‖gradient (dualBall u) y‖ ∧
      ‖gradient (dualBall u) y‖ ≤ b*‖y-gradient u 0‖^d := by
  obtain ⟨hma,_,_,hm,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have h0 : (0:E) ∈ ball (0:E) 1 := mem_ball_self one_pos
  have hp : gradient u 0 ∈ slopes (ball 0 1) u 0 := by simp [hm]
  have hi := (low_dimension_full_range hd he hc hlaw ho hX hfull hb rock hd3).1
  obtain ⟨hF,hdual⟩ := continuous_interior_ranks hc hlaw ho hX hfull hb
  have hzero := dualBall_slope hc h0 hp
  rw [(hdual _ hi).2,mem_singleton_iff] at hzero
  have ht : Tendsto (gradient (dualBall u)) (𝓝 (gradient u 0)) (𝓝 0) := by
    have h := (hF.continuousAt (ho.mem_nhds hi)).tendsto
    rwa [← hzero] at h
  obtain ⟨c,C,hc0,hC,H⟩ := inverse_slope_scale μ hd hd3 he isOpen_ball h0 hc hma hp
  refine ⟨(C^d)⁻¹,(c^d)⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually H,ho.mem_nhds hi] with y hy hyX
  obtain ⟨hx,hx'⟩ := hdual y hyX
  have hs := (dual_pair_iff (y:=y) hc hx).mp (by simp [hx'])
  exact invert_slope_powers (NeZero.ne d) (norm_nonneg _) (norm_nonneg _) hc0 hC (hy y hs)
end P21481
