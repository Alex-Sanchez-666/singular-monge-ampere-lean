import P21481.FixedSliceInball
import P21481.VolumeOfContraction
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem slice_contraction_bound (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) {K J : Set E} (hc : Convex ℝ J) (hj : IsCompact J)
    (hz : (0:E) ∈ J) (hsub : K ⊆ J) (hpos : 0 < κ.real (Vᗮ.subtype ⁻¹' K))
    {z : Vᗮ} {r b : ℝ} (hi : closedBall (L.symm z) r ⊆ L ⁻¹' K)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (hcore : ∀ x : Vᗮ, closedBall (L.symm x) (b*r) ⊆ L ⁻¹' J → (x:E) ∈ K) :
    let S := Vᗮ.subtype ⁻¹' K
    let T := Vᗮ.subtype ⁻¹' J
    1 ≤ κ.real T / κ.real S ∧ κ.real T / κ.real S ≤ ((1-b)^Module.finrank ℝ Vᗮ)⁻¹ := by
  intro S T
  have ht : κ T ≠ ∞ := by
    have hs : T ⊆ closedBall 0 (diam J) := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      change ‖(x:E)‖ ≤ _
      simpa using dist_le_diam_of_mem hj.isBounded (show (x:E) ∈ J from hx) hz
    exact ((measure_mono hs).trans_lt measure_closedBall_lt_top).ne
  have hst : S ⊆ T := preimage_mono hsub
  apply volume_of_contraction κ (ne_top_of_le_ne_top ht (measure_mono hst)) hst hpos ht
    (sub_pos.mpr hb.2) (b • z)
  intro y hy
  refine hcore ((1-b) • y + b • z) ?_
  have hy' : L.symm (y:E) ∈ L ⁻¹' J := by
    rw [mem_preimage,L.apply_symm_apply]
    exact hy
  have hu : closedBall (L.symm z) r ⊆ L ⁻¹' J := hi.trans (preimage_mono hsub)
  have hh := convex_ball_mix (hc.linear_preimage L.toLinearMap) hu hy' hb.1
    (sub_nonneg.mpr hb.2.le) (by ring)
  change closedBall (L.symm ((1-b) • (y:E) + b • (z:E))) _ ⊆ _
  rw [map_add,map_smul,map_smul,add_comm]
  exact hh

end P21481
