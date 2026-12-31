import P21481.SupportFlatness
import P21481.FlatQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem quadratic_separation_interior {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u)
    (hsep : ∀ z ∈ frontier X, ∃ n ∈ outerNormals X z, ‖n‖ = 1 ∧
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ y ∈ X, ‖y-z‖ < δ → c * ‖y-z‖^2 ≤ |⟪n,y-z⟫|) :
    gradient u 0 ∈ X := by
  by_contra hn
  obtain ⟨_,_,hm,_,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have hf : gradient u 0 ∈ frontier X := by rw [frontier,ho.interior_eq]; exact ⟨hm,hn⟩
  obtain ⟨n,hn',hu,c,δ,hc',hδ,hs⟩ := hsep _ hf
  let K := Submodule.span ℝ (outerNormals X (gradient u 0))
  have hi : n ∈ K := Submodule.subset_span hn'
  have hj : 0 < Module.finrank ℝ K := by
    by_contra! hh
    have hK := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    rw [hK] at hi
    have : n = 0 := hi
    simp [this] at hu
  have hdim := range_dimension hd he hc hlaw ho hX hfull hb rock
  have hlt : 2 * Module.finrank ℝ K < d := lt_of_lt_of_le hdim (Nat.sub_le _ _)
  obtain ⟨C,_,h⟩ := support_flatness hd he hc hlaw ho hX hfull hb rock
  exact flat_no_quadratic K hi hu (flat_exponent_gt hlt hj) hc' hδ hs h
end P21481
