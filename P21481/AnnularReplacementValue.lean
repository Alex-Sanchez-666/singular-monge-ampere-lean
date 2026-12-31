import P21481.RadialAnnulusQuadratic
import P21481.ModelRadialSections
import P21481.ReplacementValueEstimate
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem annular_replacement_value (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ a > (0:ℝ), ∃ c > (0:ℝ), ∀ (x₀ : E) (r : ℝ), 0 < r →
      (∀ x ∈ ball x₀ r, ‖x‖ ∈ Ioo (1/2:ℝ) 2) →
      ∀ (U : E → ℝ) (n : E) (w δ ε : ℝ), δ ≤ a/16*r^2 → 0 ≤ ε → ε ≤ 1/2 →
      ConvexOn ℝ (ball x₀ r) U →
      (∀ x ∈ ball x₀ r, |removePlane U n w x - W x| ≤ δ) →
      (∀ A ⊆ ball x₀ r, MeasurableSet A →
        ENNReal.ofReal (1-ε) * μ (slopeImage (ball x₀ r) W A) ≤ μ (slopeImage (ball x₀ r) U A) ∧
        μ (slopeImage (ball x₀ r) U A) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x₀ r) W A)) →
      ∃ V : E → ℝ, ConvexOn ℝ (ball x₀ (c*r)) V ∧
        (∀ A ⊆ ball x₀ (c*r), MeasurableSet A →
          μ (slopeImage (ball x₀ (c*r)) V A) = μ (slopeImage (ball x₀ r) W A)) ∧
        ∀ x ∈ ball x₀ (c*r), |removePlane U n w x - V x| ≤ a/2*ε*r^2 ∧
          |V x - W x| ≤ δ + a/2*ε*r^2 := by
  intro W
  have hω : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  obtain ⟨a,ha,b,hb,hq⟩ := radial_annulus_quadratic (E := E) (Nat.zero_lt_of_lt hd) hω
  obtain ⟨c,hc,h⟩ := replacement_value_estimate μ dir cmp ha hb
  refine ⟨a,ha,c,hc,?_⟩
  intro x₀ r hr hx U n w δ ε hδ he he' hu hclose hm
  have hw : ConvexOn ℝ univ W :=
    (model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω).1
  obtain ⟨m,z,hz⟩ := hq x₀ (Ioo_subset_Icc_self (hx x₀ (mem_ball_self hr)))
  exact h x₀ r hr U W m n z w δ ε hδ he he' hu
    (hw.subset (subset_univ _) (convex_ball _ _))
    (fun x h' => hz x (Ioo_subset_Icc_self (hx x h'))) hclose hm

end P21481
