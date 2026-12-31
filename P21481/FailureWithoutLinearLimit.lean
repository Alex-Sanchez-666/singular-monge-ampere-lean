import P21481.ValueFailureSequence
import P21481.ExcludeRadialLinearLimit
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem failure_without_linear_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    (¬ ∃ e > (0:ℝ), ∃ K > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ,
      u.Pinched ε → (∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s) →
      ∀ x : E, x ≠ 0 → |u.f x - W x| / ‖x‖^κ ≤ K*ε) →
    ∃ (A ε : ℕ → ℝ) (v : ℕ → EntirePotential μ) (y : ℕ → E),
      Tendsto A atTop (𝓝 0) ∧ Tendsto (fun i => ε i / A i) atTop (𝓝 0) ∧
      (∀ i, 0 < A i ∧ 0 ≤ ε i ∧ (v i).Pinched (ε i) ∧
        (∀ z : E, |(v i).f z - W z| ≤ A i * ‖z‖^κ) ∧
        ‖y i‖ = 1 ∧ A i / 2 < |(v i).f (y i) - W (y i)|) ∧
      ∀ (φ : ℕ → ℕ) (Z : E → ℝ),
        TendstoLocallyUniformlyOn (fun i z => ((v (φ i)).f z - W z) / A (φ i))
          Z atTop {x : E | x ≠ 0} → ¬ RadialLinearSolution Z := by
  intro d κ W bad
  obtain ⟨A,ε,v,y,hA,hε,h⟩ := value_failure_sequence μ alex bl bm hd bad
  refine ⟨A,ε,v,y,hA,hε,h,?_⟩
  intro φ Z hc
  refine exclude_radial_linear_limit hd spec ?_ ?_ hc
  · intro i x
    obtain ⟨ha,_,_,hb,_⟩ := h (φ i)
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm]
    exact hb x
  · intro i
    obtain ⟨ha,_,_,_,hy,hh⟩ := h (φ i)
    refine ⟨_,hy,?_⟩
    rw [abs_div,abs_of_pos ha,lt_div_iff₀ ha]
    linarith

end P21481
