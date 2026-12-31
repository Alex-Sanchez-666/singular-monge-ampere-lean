import P21481.FlatTube
import P21481.FlatOutputVolume
import P21481.FlatSegment
import P21481.TargetSupport
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {u : E → ℝ}

theorem flat_escape (K : Submodule ℝ E) (ho : IsOpen X) (hX : Convex ℝ X)
    (hm : m ∈ closure X) (h0 : m ∈ slopes (ball (0:E) 1) u 0)
    (ha : 0 < a) (hs : 0 < s) (hr : 0 < r)
    (hz : ∀ w : K, ‖w‖ ≤ 2*a → z + (w:E) ∈ outerNormals X m)
    (ht : flatTube K z a s ⊆ ball (0:E) 1)
    (hout : ∀ x ∈ ball (0:E) 1, ∀ y ∈ slopes (ball 0 1) u x, y ∉ X → y = m)
    (hv : μ.real (closedBall (0:E) (2*r)) * (s/a) ^ Module.finrank ℝ K <
      μ.real (slopeImage (ball 0 1) u (flatTube K z a s))) :
    ∃ v ∈ X, ‖v-m‖ = r ∧ a * ‖K.orthogonalProjectionOnto (v-m)‖ ≤ s*r := by
  by_contra hn
  apply hv.not_ge
  apply flat_output_volume μ K (div_pos hs ha) (m := m)
  rintro y ⟨x,hx,hy⟩
  by_cases hi : y ∈ X
  · have hh := monotone_slopes (mem_ball_self one_pos) (ht hx) h0 hy
    rw [sub_zero] at hh
    have hpos : 0 ≤ ⟪x,y-m⟫ := by
      rw [real_inner_comm,inner_sub_left]
      exact sub_nonneg.mpr hh
    have hp := flat_tube_projection K ha hs hz hx hi hpos
    have hd : ‖y-m‖ ≤ r := le_of_not_gt fun he =>
      hn (flat_segment K ho hX hm hi hr he hp)
    refine ⟨hd,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
    exact hp.trans (mul_le_mul_of_nonneg_left hd hs.le)
  rw [hout x (ht hx) y hy hi]
  simp only [sub_self,norm_zero,map_zero]
  exact ⟨hr.le,by positivity⟩
end P21481
