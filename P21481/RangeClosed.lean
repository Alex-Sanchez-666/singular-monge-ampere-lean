import P21481.ContactSumProof
import P21481.DistributionRange
import P21481.RangeDimension
import P21481.ContactRigidity
import P21481.ContourProperties
import P21481.BoundaryContours
import P21481.InverseRankScale
import P21481.SupportFlatness
import P21481.QuadraticSeparation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}



open scoped ContDiff

theorem distribution_range_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    gradient u 0 ∈ closure X ∧ RangeTopology u X ∧
    2 * Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) < d - 1 ∧
    ∀ j : ℕ, 2*j < d-1 →
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧ RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧
      Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧
      (∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient (supportConjugate X H) 0))) = j := by
  exact distribution_range hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX)

theorem low_dimension_full_range_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hd3 : d ≤ 3) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      QuantileHomeomorphism u (ball (0:E) 1) X := by
  exact low_dimension_full_range hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX) hd3

theorem contact_rigidity_proved (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    {y : E} (hy : y ∈ closure X)
    (hball : ∃ x ∈ ball (0:E) 1, x ∈ slopes (closure X) (dualBall u) y)
    (hpair : (slopes (closure X) (dualBall u) y).Nontrivial) :
    y = m ∧ slopes (closure X) (dualBall u) y = outerNormals X m := by
  exact contact_rigidity hc hlaw ho hX hfull hb (contact_sum_proved hc hX) hm hy hball hpair

theorem quantile_contour_properties_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    let C := slopeRegion (slopes (ball 0 1) u)
    let Γ := fun a : ℝ => gradient u '' sphere (0:E) a
    ∀ a : ℝ, 0 < a → a < 1 →
      C a = gradient u '' closedBall (0:E) a ∧ frontier (C a) = Γ a ∧
      (gradient u 0 ∈ X → Nonempty (closedBall (0:E) a ≃ₜ C a) ∧
        gradient (dualBall u) '' Γ a = sphere (0:E) a) ∧
      (gradient u 0 ∈ frontier X → gradient u 0 ∈ Γ a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient u 0}) := by
  exact quantile_contour_properties hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX)

theorem boundary_contours_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hm : gradient u 0 ∈ frontier X) :
    let C := slopeRegion (slopes (ball 0 1) u)
    let Γ := fun a : ℝ => gradient u '' sphere (0:E) a
    ∃ (e : E) (T : E → E), ‖e‖ = 1 ∧ T (gradient u 0) = 0 ∧
      (∃ H : ↥(insert (gradient u 0) X) ≃ₜ ↥(insert 0 (ball e 1)), ∀ y, (H y : E) = T y) ∧
      ∀ a : ℝ, 0 < a → a < 1 →
        Nonempty (closedBall (0:E) a ≃ₜ C a) ∧ frontier (C a) = Γ a ∧
        T '' C a = closedBall (a • e) a ∧ T '' Γ a = sphere (a • e) a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient u 0} := by
  exact boundary_contours hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX) hm

theorem inverse_rank_scale_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hd3 : d ≤ 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in 𝓝 (gradient u 0),
      a*‖y-gradient u 0‖^d ≤ ‖gradient (dualBall u) y‖ ∧
      ‖gradient (dualBall u) y‖ ≤ b*‖y-gradient u 0‖^d := by
  exact inverse_rank_scale hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX) hd3

theorem support_flatness_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    let m := gradient u 0
    let K := Submodule.span ℝ (outerNormals X m)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ X, ‖y-m‖ = r ∧
      ‖K.orthogonalProjectionOnto (y-m)‖ ≤ C * r ^ flatExponent d (Module.finrank ℝ K) := by
  exact support_flatness hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX)

theorem quadratic_separation_interior_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (hsep : ∀ z ∈ frontier X, ∃ n ∈ outerNormals X z, ‖n‖ = 1 ∧
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ y ∈ X, ‖y-z‖ < δ → c * ‖y-z‖^2 ≤ |⟪n,y-z⟫|) :
    gradient u 0 ∈ X := by
  exact quadratic_separation_interior hd he hc hlaw ho hX hfull hb (contact_sum_proved hc hX) hsep
end P21481
