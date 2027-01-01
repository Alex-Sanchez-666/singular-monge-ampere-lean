import P21481.FastDomain
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem iterated_level_expansion (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ b > (1:ℝ), ∀ (V : Submodule ℝ E) (D : Set E) (u : E → ℝ) (H : ℝ),
      FastDomain μ V D u H → ∀ x ∈ D, u x ≤ 1 →
      ∀ j : ℕ, (2:ℝ)^j ≤ H → (b^j) • x ∈ D ∧ u ((b^j) • x) ≤ 2^j := by
  obtain ⟨b,hb,h⟩ := uniform_fast_contraction μ
  refine ⟨b,hb,?_⟩
  intro V D u H f x hx hu j hj
  induction j with
  | zero => simpa using And.intro hx hu
  | succ j ih =>
    rw [pow_succ] at hj
    obtain ⟨h1,h2⟩ := ih (by linarith [show (0:ℝ) < 2^j by positivity])
    obtain ⟨h3,h4⟩ := h D u H f.opened f.bounded f.convex f.cont f.center f.zero
      f.bounds f.boundary f.even f.mass _ (by positivity) hj _ (subset_closure h1) (by linarith)
    rw [pow_succ' b, mul_smul,pow_succ]
    exact ⟨h3,h4.le⟩

end P21481
