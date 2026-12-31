import P21481.ScaledLimitTrace
import P21481.NonlinearLimitOfValueFailure
import P21481.RadialSolutionOfTrace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem high_branch_value (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ K > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ,
      u.Pinched ε → (∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s) →
      ∀ x : E, x ≠ 0 → |u.f x - W x| / ‖x‖^κ ≤ K*ε := by
  intro d κ W
  by_contra bad
  obtain ⟨a,ε,u,_,ha,ht,h,Z,φ,hφ,hz,hn⟩ :=
    nonlinear_limit_of_value_failure μ dir cmp reg sch spec alex bl bm hd bad
  have hh := scaled_limit_trace μ dir cmp reg modulus hd (u := u ∘ φ) (Z := Z)
    (a := a ∘ φ) (ε := ε ∘ φ) (ha.comp hφ.tendsto_atTop) (fun i => (h (φ i)).1)
    (ht.comp hφ.tendsto_atTop) (fun i => (h (φ i)).2.1) (fun i => (h (φ i)).2.2.1)
    (fun i => (h (φ i)).2.2.2.1) (fun _ hx => hz.tendsto_at hx)
  apply hn
  refine radial_solution_of_trace ?_ (fun r hr θ hθ => (hh r hr θ hθ).2)
  intro x hx
  have hp := norm_pos_iff.mpr hx
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hc := (hh ‖x‖ hp _ he).1
  rwa [smul_inv_smul₀ hp.ne'] at hc

theorem high_branch_linear (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ,
      u.Pinched ε → (∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s) →
      ∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ u.f x,
        |u.f x - W x| / ‖x‖^κ + ‖p-gradient W x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*ε := by
  intro d κ W
  obtain ⟨e,he,K,hK,h⟩ := high_branch_value μ dir cmp reg sch modulus spec alex bl bm hd
  obtain ⟨δ,hδ,C,hC,hs⟩ := linear_slopes_of_value μ dir cmp reg sch hd hK
  refine ⟨min e δ,lt_min he hδ,C,hC,?_⟩
  intro ε hε u hu hl
  obtain ⟨h1,h2⟩ := le_min_iff.mp hε.2
  exact hs ε ⟨hε.1,h2⟩ u hu (h ε ⟨hε.1,h1⟩ u hu hl)

end P21481
