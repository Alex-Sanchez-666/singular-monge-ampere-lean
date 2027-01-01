import P21481.FastHeightBound
import P21481.EllipsoidLongPacking
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem long_ellipsoid_height (μ : Measure E) [μ.IsAddHaarMeasure] (M : ℝ) :
    ∃ A : ℝ, ∀ (V : Submodule ℝ E) (g : E), g ∈ Vᗮ → ‖g‖ = 1 →
      ∀ (R L : ℝ), 1 ≤ R → R ≤ L → A ≤ L →
      ∀ (u : E → ℝ) (H : ℝ), FastDomain μ V (blockEllipsoid V R L) u H → M < H := by
  let C := (2:ℝ≥0∞) * (ENNReal.ofReal (M^Module.finrank ℝ E) *
      (μ (closedBall (0:E) (2*(Module.finrank ℝ E:ℝ))) * μ (closedBall (0:E) 2)))
  have hf : C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne))
  let v := μ (ball (0:E) (1/2))
  have hv : 0 < v.toReal := ENNReal.toReal_pos
    (measure_ball_pos μ (0:E) (by norm_num : (0:ℝ)<1/2)).ne' measure_ball_ne_top
  obtain ⟨N,hN⟩ := exists_nat_gt (C.toReal / v.toReal)
  refine ⟨2*(N:ℝ),?_⟩
  intro V g hg hu R L hr hl hL u H f
  by_contra! h
  have hi := (ball_subset_ball hr).trans (block_ellipsoid_inner V (zero_lt_one.trans_le hr) hl)
  have h1 := ellipsoid_long_packing μ V hg hu hr hl hL
  have h2 := ENNReal.toReal_mono hf (h1.trans (f.volume_of_height_bound hi h))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h2
  exact ((div_lt_iff₀ hv).mp hN).not_ge h2

end P21481
