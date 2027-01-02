import P21481.RankApproximation
import P21481.RankGradientLimit
import P21481.RankUniformSlopes
import P21481.RankSubsequence
import P21481.RankLimitLaw
import P21481.RankDataUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Moment-free existence for the spherical-uniform rank law. No absolute
continuity, moment or support assumption on the target is needed. -/
theorem rank_transport_exists (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : Measure E) [IsProbabilityMeasure P] :
    ∃ u : E → ℝ, ConvexOn ℝ (ball (0:E) 1) u ∧ u 0 = 0 ∧
      (rankLaw μ).map (gradient u) = P := by
  obtain ⟨q,F,H,hq,hb⟩ := rank_transport_approximation μ P
  have hc (n : ℕ) : ConvexOn ℝ (ball (0:E) 1) (F n) :=
    (H n).2.2.1.subset (subset_univ _) (convex_ball _ _)
  have hm (n : ℕ) := (H n).1
  have he (n : ℕ) := (H n).2.2.2.2
  have hs := fun (r : ℝ) (hr : r < 1) => rank_uniform_slopes μ P hc hm he hb hr
  obtain ⟨φ,hφ,u,hu,hz,ht⟩ := rank_subsequence F hc (fun n => (H n).2.2.2.1) hs
  refine ⟨u,hu,hz,?_⟩
  apply rank_limit_law μ P (F := F ∘ φ) (q := q ∘ φ) (fun n => hm _) (fun n => he _)
    (fun y => (hq y).comp hφ.tendsto_atTop)
  apply rank_gradient_limit μ (fun n => hc (φ n)) hu ht
  intro x hx
  obtain ⟨L,_,hL⟩ := hs _ (mem_ball_zero_iff.mp hx)
  exact ⟨L,fun n => hL (φ n) x le_rfl⟩

/-- The potential in the introduction is unique on the open ball.
Its values outside this domain are immaterial. -/
theorem rank_transport_exists_unique (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : Measure E) [IsProbabilityMeasure P] :
    ∃ u : E → ℝ, ConvexOn ℝ (ball (0:E) 1) u ∧ u 0 = 0 ∧
      (rankLaw μ).map (gradient u) = P ∧
      ∀ v : E → ℝ, ConvexOn ℝ (ball (0:E) 1) v → v 0 = 0 →
        (rankLaw μ).map (gradient v) = P →
        EqOn u v (ball (0:E) 1) ∧
        EqOn (slopes (ball 0 1) u) (slopes (ball 0 1) v) (ball (0:E) 1) ∧
        dualBall u = dualBall v ∧
        ∀ᵐ x ∂μ, x ∈ ball (0:E) 1 → gradient u x = gradient v x := by
  obtain ⟨u,hu,hz,he⟩ := rank_transport_exists μ P
  exact ⟨u,hu,hz,he,fun _ hv h0 h => rank_data_unique μ hu hv hz h0 he h⟩
end P21481
