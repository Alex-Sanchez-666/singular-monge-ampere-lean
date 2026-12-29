import P21481.ExtensionContact
import P21481.ExtensionShift
import P21481.InteriorRanks
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem ext_image_inside (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hs : ∀ z ∈ ball (0:E) 1, slopes (ball 0 1) u z ⊆ closure X)
    {A : Set E} (hA : A ⊆ ball (0:E) 1) :
    slopeImage (ball 0 1) u A ⊆ slopeImage (extDomain X u) (extQuantile X u) A := by
  rintro p ⟨z,hz,hp⟩
  have hz' := hA hz
  refine ⟨z,hz,(ext_duality hc hs (ball_in_ext X hc hz') (hs z hz' hp)).mpr ?_⟩
  exact fun w _ => dualBall_slope hc hz' hp w (mem_univ _)

open MeasureTheory
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : E → ℝ}

theorem ext_image_mass_le (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {A : Set E} (hA : A ⊆ extDomain X u) :
    (rankLaw μ).map (gradient u) (slopeImage (extDomain X u) (extQuantile X u) A) ≤
    (rankLaw μ).map (gradient u) (slopeImage (ball 0 1) u (A ∩ ball 0 1)) := by
  have hs := fun z (hz : z ∈ ball (0:E) 1) => slopes_in_closure hc
    (dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hc) hfull) hX hz
  apply measure_mono_ae
  filter_upwards [hfull] with y hy
  rintro ⟨z,hz,hp⟩
  have h := (ext_duality hc hs (hA hz) (subset_closure hy)).mp hp
  have hi : y ∈ interior (closure X) := interior_maximal subset_closure ho hy
  rw [slopes_restrict (dual_convex hc) (subset_univ _) hi] at h
  have hz' := interior_ranks hc hlaw ho hX hb hy h
  exact ⟨z,⟨hz,hz'⟩,(dual_pair_iff hc hz').mp h⟩
end P21481
