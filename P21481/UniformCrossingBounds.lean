import P21481.FastDomain
import P21481.CrossingBallBounds
import P21481.RadialProductBallBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem uniform_crossing_bounds (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ (V : Submodule ℝ E) (D : Set E) (u : E → ℝ)
      (H : ℝ), FastDomain μ V D u H → 1 < H →
      ∀ e ∈ V, ∀ g ∈ Vᗮ, ‖e‖ = 1 → ‖g‖ = 1 →
      ∀ r s, UnitCrossing D u e r → UnitCrossing D u g s →
      a ≤ s ∧ r ≤ B ∧ (s ≤ 2*r → a/2 ≤ r ∧ ∀ x ∈ ball (0:E) (a/2), x ∈ D ∧ u x ≤ 1) := by
  let M := 2*(Module.finrank ℝ E : ℝ)
  let m := fun t : ℝ => μ (closedBall (0:E) t)
  have hp (t : ℝ) (ht : 0 < t) : 0 < m t :=
    (measure_ball_pos μ (0:E) ht).trans_le (measure_mono ball_subset_closedBall)
  have hm : 0 < M := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold M
    positivity
  have hc := ENNReal.mul_pos (hp 1 one_pos).ne' (hp (1/(2*M)) (by positivity)).ne'
  have ht : 2 * (m M * m 2) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      measure_closedBall_lt_top.ne)
  obtain ⟨a,ha,B,hB,hbound⟩ := radial_product_ball_bounds μ hc ht
  refine ⟨a,ha,B,hB,?_⟩
  intro V D u H f hH e he g hg he' hg' r s hr hs
  obtain ⟨hi,ho⟩ := crossing_ball_bounds V f.convex f.cont f.center f.zero
    (fun x hx => (f.bounds x hx).2) f.boundary f.order he hg he' hg' hr hs
  have h := fast_section_product μ f.opened f.bounded f.convex f.cont f.center f.zero
    f.bounds f.boundary f.even f.mass one_pos hH.le
  simp only [one_pow,ENNReal.ofReal_one,one_mul] at h
  have hsub : ball (0:E) r ⊆ {x ∈ closure D | u x ≤ 1} := by
    intro x hx
    obtain ⟨hd,hu⟩ := hi x (ball_subset_closedBall hx)
    exact ⟨subset_closure hd,hu⟩
  obtain ⟨h1,h2⟩ := hbound _ r s hr.pos hs.pos hsub ho h.1 h.2
  refine ⟨h1,h2,?_⟩
  intro h3
  have h4 : a/2 ≤ r := by linarith
  exact ⟨h4,fun x hx => hi x (ball_subset_closedBall (ball_subset_ball h4 hx))⟩

end P21481
