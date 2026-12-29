import P21481.QuantileHomeomorphism
import P21481.MedianFiber
import P21481.FullSupport
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

def RangeTopology (u : E → ℝ) (X : Set E) : Prop :=
  let m := gradient u 0
  let B := ball (0:E) 1
  let N := outerNormals X m
  let F := gradient (dualBall u)
  ContinuousOn (gradient u) B ∧ ContinuousOn F X ∧
    {x ∈ B | gradient u x = m} = B ∩ N ∧
    (m ∈ X → QuantileHomeomorphism u B X) ∧
    (m ∈ frontier X → QuantileHomeomorphism u (B \ N) X ∧ B \ F '' X = B ∩ N)

theorem range_topology {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) : RangeTopology u X := by
  obtain ⟨_,_,_,hm,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have hQ := fun x (hx : x ∈ ball (0:E) 1) =>
    quantile_singleton hc hlaw ho hX hfull hb rock hm hx
  have hcont := continuous_gradient_singletons isOpen_ball hc (Subset.refl _)
    (fun x hx => ⟨_,hQ x hx⟩)
  obtain ⟨hF,hdual⟩ := continuous_interior_ranks hc hlaw ho hX hfull hb
  have hr := rank_image hc hlaw ho hX hfull hb rock hm
  refine ⟨hcont,hF,?_,?_,?_⟩
  · ext x
    simp only [mem_ofPred_eq,mem_inter_iff]
    refine and_congr_right fun hx => ?_
    have hf := median_fiber hc hlaw ho hX hfull hb rock hm hx
    rw [hQ _ hx,mem_singleton_iff,eq_comm] at hf
    exact hf
  · intro hi
    apply quantile_homeomorphism_of_image hc hQ hF hdual
    rw [hr]
    ext x
    simp [hi]
  intro hbdy
  have hout : gradient u 0 ∉ X := by
    rw [frontier,ho.interior_eq] at hbdy
    exact hbdy.2
  have him : gradient (dualBall u) '' X = ball (0:E) 1 \ outerNormals X (gradient u 0) := by
    rw [hr]
    ext x
    simp [hout]
  refine ⟨quantile_homeomorphism_of_image hc hQ hF hdual him,?_⟩
  rw [him]
  ext x
  simp only [Set.mem_sdiff,mem_inter_iff]
  tauto
end P21481
