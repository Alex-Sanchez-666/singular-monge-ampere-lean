import P21481.DirichletProof
import P21481.RigidityReduced
import P21481.ZeroComparisonProof
import P21481.ReplacementSupremum
import P21481.PreliminaryRigidity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replacement_supremum_dirichlet (μ : Measure E) [μ.IsAddHaarMeasure]
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (g : E) (k ε : ℝ), ConvexOn ℝ (ball x r) U →
    0 ≤ ε →
    let errors := (fun y => |removePlane U g k y - W y|) '' ball x r
    let η := sSup errors
    BddAbove errors → η/r^2 + ε ≤ δ →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ V : E → ℝ,
      let D := ball x (c*r)
      let H := fderiv ℝ (gradient (fun w => V (x + r • w) / r^2))
      D ⊆ ball x r ∧ ConvexOn ℝ D V ∧
      (∀ y ∈ D, ContDiffAt ℝ 2 V y ∧
        (fderiv ℝ (gradient V) y).det = (fderiv ℝ (gradient W) y).det) ∧
      sSup ((fun y => |removePlane U g k y - V y|) '' D) ≤ C*ε*r^2 ∧
      sSup ((fun y => |(V-W) y|) '' D) + r*sSup ((fun y => ‖gradient (V-W) y‖) '' D) +
        r^2*sSup ((fun y => ‖fderiv ℝ (gradient (V-W)) y‖) '' D) ≤ C*(η+ε*r^2) ∧
      ∀ y ∈ ball (0:E) c, (∀ v, m*‖v‖^2 ≤ ⟪H y v,v⟫ ∧ ⟪H y v,v⟫ ≤ B*‖v‖^2) ∧
        ∀ z ∈ ball (0:E) c, ‖H y - H z‖ ≤ M*Real.sqrt ‖y-z‖ := by
  exact replacement_supremum μ (alexandrov_dirichlet_proved μ) (alexandrov_zero_comparison_proved μ) reg sch hd
end P21481
