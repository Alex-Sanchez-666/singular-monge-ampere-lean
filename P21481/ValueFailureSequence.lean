import P21481.NormalizeValueFailure
import P21481.QualitativeStability
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem value_failure_sequence (μ : Measure E) [μ.IsAddHaarMeasure]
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
      ∀ i, 0 < A i ∧ 0 ≤ ε i ∧ (v i).Pinched (ε i) ∧
        (∀ z : E, |(v i).f z - W z| ≤ A i * ‖z‖^κ) ∧
        ‖y i‖ = 1 ∧ A i / 2 < |(v i).f (y i) - W (y i)| := by
  intro d κ W bad
  push Not at bad
  let t := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hp (i) : 0 < t i := by unfold t; positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose e he h using fun i => qualitative_stability μ alex bl bm hd (hp i)
  choose ε hε u hu hl x hx hx' using fun i => bad (e i) (he i) (t i)⁻¹ (inv_pos.mpr (hp i))
  choose A hA v hv hb y hy hy' using fun i =>
    normalize_value_failure μ hd (mul_nonneg (inv_pos.mpr (hp i)).le (hε i).1) (hu i)
      (h i _ ((hu i).mono (hε i).2) (hl i)) _ (hx i) (hx' i)
  have ha (i) : 0 < A i :=
    lt_of_le_of_lt (mul_nonneg (inv_pos.mpr (hp i)).le (hε i).1) (hA i).1
  refine ⟨A,ε,v,y,?_,?_,fun i => ⟨ha i,(hε i).1,hv i,hb i,hy i,hy' i⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (ha i).le) (fun i => (hA i).2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => div_nonneg (hε i).1 (ha i).le) ?_
    intro i
    rw [div_le_iff₀ (ha i)]
    exact (inv_mul_le_iff₀ (hp i)).mp (hA i).1.le

end P21481
