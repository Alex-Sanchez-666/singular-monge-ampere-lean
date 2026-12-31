import P21481.EntirePotential
import P21481.DyadicFunctionalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem finite_plateau_test (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∃ ε > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched ε →
      ∀ t > 0, (∀ n : ℤ, n.natAbs ≤ m → |u.P (t * 2 ^ n) / u.P t - 1| ≤ ε) →
      |u.P t - radialFunctional μ| < η := by
  by_contra! bad
  let e := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hp (i) : 0 < e i := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu t ht hr hbad using fun i => bad i (e i) (hp i)
  have hy (n : ℤ) : Tendsto (fun i => (u i).P (t i * 2 ^ n) / (u i).P (t i)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro r hpos
    filter_upwards [eventually_ge_atTop n.natAbs,he.eventually (gt_mem_nhds hpos)] with i hi hi'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hr i n hi) hi'
  have hl : Tendsto (fun i => (u i).P (t i)) atTop (𝓝 (radialFunctional μ)) :=
    dyadic_functional_limit μ alex bl bm hd (fun i => (u i).f) t ht
      (fun i => (u i).convex) (fun i => (u i).nonneg) (fun i => (u i).zero)
      (fun i => (u i).ν) (fun i => (u i).mass) hy he hu
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hl η hη).exists
  rw [Real.dist_eq] at hi
  exact (hbad i).not_gt hi

end P21481
