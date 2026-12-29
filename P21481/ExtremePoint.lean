import P21481.ZeroExtreme
import Mathlib.Analysis.Convex.Extreme

open Set MeasureTheory
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Extremality survives restriction to any subset containing zero. -/
theorem zero_extreme (ho : IsOpen D) (hz : (0:E) ∈ D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {S : Set E} (hs : S ⊆ D) (h0 : (0:E) ∈ S) :
    (0:E) ∈ ({z ∈ S | u z ≤ 0}).extremePoints ℝ := by
  have hscale (x : E) (hx : x ∈ S ∧ u x ≤ 0) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      a • x ∈ D ∧ u (a • x) = 0 := by
    have h := (hc.convex_le 0) (show x ∈ {z ∈ D | u z ≤ 0} from ⟨hs hx.1,hx.2⟩)
      (show (0:E) ∈ {z ∈ D | u z ≤ 0} from ⟨hz,hu.le⟩) ha (sub_nonneg.mpr ha')
      (by linarith : a + (1-a) = 1)
    rw [smul_zero, add_zero] at h
    exact ⟨h.1, le_antisymm h.2 (hn _ h.1)⟩
  refine ⟨⟨h0,hu.le⟩,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,hxy⟩
  obtain ⟨hx',hxu⟩ := hscale x hx a ha.le (by linarith)
  obtain ⟨hy',hyu⟩ := hscale y hy b hb.le (by linarith)
  have he : -(a • x) = b • y := (neg_eq_of_add_eq_zero_right hxy)
  rw [← he] at hy' hyu
  exact (smul_eq_zero.mp (no_symmetric_zero ho hz hc hu hn hma hx' hy' hxu hyu)).resolve_left ha.ne'
end P21481
