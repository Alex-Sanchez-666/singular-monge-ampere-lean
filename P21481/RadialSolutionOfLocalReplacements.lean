import P21481.RadialSolutionOfTrace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem radial_solution_of_local_replacements {d : ℕ} (hd : 0 < d)
    (he : Module.finrank ℝ E = d) {ω : ℝ} (hω : 0 < ω) {Z : E → ℝ} :
    let W := modelRadial (E := E) d ω
    (∀ x ≠ (0:E), ContDiffAt ℝ 2 Z x ∧
      ∃ (D : Set E) (a : ℕ → ℝ) (V : ℕ → E → ℝ), IsOpen D ∧ x ∈ D ∧ (0:E) ∉ D ∧
        Tendsto a atTop (𝓝 0) ∧ (∀ i, 0 < a i) ∧
        (∀ᶠ i in atTop, ∀ y ∈ D, ContDiffAt ℝ 2 (V i) y ∧
          (fderiv ℝ (gradient (V i)) y).det = (fderiv ℝ (gradient W) y).det) ∧
        Tendsto (fun i => fderiv ℝ (gradient ((a i)⁻¹ • (V i - W))) x)
          atTop (𝓝 (fderiv ℝ (gradient Z) x))) →
    RadialLinearSolution Z := by
  intro W h
  refine radial_solution_of_trace (fun x hx => (h x hx).1) ?_
  intro r hr θ hθ
  obtain ⟨hz,D,a,V,ho,hx,h0,ha,hp,hv,ht⟩ :=
    h (r • θ) (smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hθ]; norm_num)))
  have hh := replacement_limit_trace hd he hω hr hθ ho hx h0 hz ha hp hv ht
  subst d
  exact hh

end P21481
