import P21481.RangeClosed
import P21481.RankPotentialLaw
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

open scoped ContDiff

theorem distribution_range_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    gradient (rankPotential μ P) 0 ∈ closure X ∧ RangeTopology (rankPotential μ P) X ∧
    2 * Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient (rankPotential μ P) 0))) < d - 1 ∧
    ∀ j : ℕ, 2*j < d-1 →
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧ RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧
      Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧
      (∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient (supportConjugate X H) 0))) = j := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact distribution_range_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb

theorem low_dimension_full_range_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hd3 : d ≤ 3) :
    gradient (rankPotential μ P) 0 ∈ X ∧ gradient (dualBall (rankPotential μ P)) '' X = ball (0:E) 1 ∧
      QuantileHomeomorphism (rankPotential μ P) (ball (0:E) 1) X := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact low_dimension_full_range_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb hd3

theorem contact_rigidity_from_law (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} (hm : slopes (ball 0 1) (rankPotential μ P) 0 = {m})
    {y : E} (hy : y ∈ closure X)
    (hball : ∃ x ∈ ball (0:E) 1, x ∈ slopes (closure X) (dualBall (rankPotential μ P)) y)
    (hpair : (slopes (closure X) (dualBall (rankPotential μ P)) y).Nontrivial) :
    y = m ∧ slopes (closure X) (dualBall (rankPotential μ P)) y = outerNormals X m := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact contact_rigidity_proved hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb hm hy hball hpair

theorem quantile_contour_properties_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    let C := slopeRegion (slopes (ball 0 1) (rankPotential μ P))
    let Γ := fun a : ℝ => gradient (rankPotential μ P) '' sphere (0:E) a
    ∀ a : ℝ, 0 < a → a < 1 →
      C a = gradient (rankPotential μ P) '' closedBall (0:E) a ∧ frontier (C a) = Γ a ∧
      (gradient (rankPotential μ P) 0 ∈ X → Nonempty (closedBall (0:E) a ≃ₜ C a) ∧
        gradient (dualBall (rankPotential μ P)) '' Γ a = sphere (0:E) a) ∧
      (gradient (rankPotential μ P) 0 ∈ frontier X → gradient (rankPotential μ P) 0 ∈ Γ a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient (rankPotential μ P) 0}) := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact quantile_contour_properties_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb

theorem boundary_contours_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hm : gradient (rankPotential μ P) 0 ∈ frontier X) :
    let C := slopeRegion (slopes (ball 0 1) (rankPotential μ P))
    let Γ := fun a : ℝ => gradient (rankPotential μ P) '' sphere (0:E) a
    ∃ (e : E) (T : E → E), ‖e‖ = 1 ∧ T (gradient (rankPotential μ P) 0) = 0 ∧
      (∃ H : ↥(insert (gradient (rankPotential μ P) 0) X) ≃ₜ ↥(insert 0 (ball e 1)), ∀ y, (H y : E) = T y) ∧
      ∀ a : ℝ, 0 < a → a < 1 →
        Nonempty (closedBall (0:E) a ≃ₜ C a) ∧ frontier (C a) = Γ a ∧
        T '' C a = closedBall (a • e) a ∧ T '' Γ a = sphere (a • e) a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient (rankPotential μ P) 0} := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact boundary_contours_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb hm

theorem inverse_rank_scale_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) (hd3 : d ≤ 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in 𝓝 (gradient (rankPotential μ P) 0),
      a*‖y-gradient (rankPotential μ P) 0‖^d ≤ ‖gradient (dualBall (rankPotential μ P)) y‖ ∧
      ‖gradient (dualBall (rankPotential μ P)) y‖ ≤ b*‖y-gradient (rankPotential μ P) 0‖^d := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact inverse_rank_scale_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb hd3

theorem support_flatness_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    let m := gradient (rankPotential μ P) 0
    let K := Submodule.span ℝ (outerNormals X m)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ X, ‖y-m‖ = r ∧
      ‖K.orthogonalProjectionOnto (y-m)‖ ≤ C * r ^ flatExponent d (Module.finrank ℝ K) := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact support_flatness_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb

theorem quadratic_separation_interior_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (hsep : ∀ z ∈ frontier X, ∃ n ∈ outerNormals X z, ‖n‖ = 1 ∧
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ y ∈ X, ‖y-z‖ < δ → c * ‖y-z‖^2 ≤ |⟪n,y-z⟫|) :
    gradient (rankPotential μ P) 0 ∈ X := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact quadratic_separation_interior_proved hd he hc (heq.trans hlaw) ho hX (by rw [heq]; exact hfull) hb hsep

end P21481
