import P21481.BMStep
import P21481.BMGridBase
import P21481.BMApproximation
import P21481.BMCoordinates
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

theorem bm_grid_estimate {U V : Set (ι → ℝ)} {T R : Finset (ι × ℝ)}
    (hU : BMGrid U T) (hV : BMGrid V R) : BMEstimate U V := by
  classical
  induction T using Finset.induction_on generalizing U V R with
  | empty =>
    induction R using Finset.induction_on generalizing U V with
    | empty =>
      exact fun _ _ hf _ _ ha hb hab H => bm_grid_base hU hV hf ha hb hab H
    | @insert c R _ ih =>
      obtain ⟨i,t⟩ := c
      exact bm_swap (bm_grid_step i t hV hU fun A B hA hB => bm_swap (ih hB hA))
  | @insert c T _ ih =>
    obtain ⟨i,t⟩ := c
    exact bm_grid_step i t hU hV fun A B hA hB => ih hA hB

theorem bm_grid_large {U : Set (ι → ℝ)} (hu : IsOpen U) (hf : volume U ≠ ∞)
    {S : Set (ι → ℝ)} (fs : volume S ≠ ∞) (h : volume.real S < volume.real U) :
    ∃ A T, BMGrid A T ∧ A ⊆ U ∧ volume.real S < volume.real A := by
  have hl : volume S < volume U := (ENNReal.toReal_lt_toReal fs hf).mp h
  obtain ⟨K,hk,hc,hlt⟩ := hu.measurableSet.exists_lt_isCompact hl
  obtain ⟨A,T,hA,ha,hs⟩ := bm_grid_between hu hf hc hk
  exact ⟨A,T,hA,hs,(ENNReal.toReal_lt_toReal fs hA.2.1).mpr (hlt.trans_le (measure_mono ha))⟩

theorem bm_volume_min_pi : OpenVolumeMin (volume : Measure (ι → ℝ)) := by
  intro U V S hu hv hs fu fv fs a b ha hb hab H
  by_contra! h
  obtain ⟨A,T,hA,hau,hsa⟩ := bm_grid_large hu fu fs (lt_min_iff.mp h).1
  obtain ⟨B,R,hB,hbv,hsb⟩ := bm_grid_large hv fv fs (lt_min_iff.mp h).2
  exact (not_lt_of_ge (bm_grid_estimate hA hB S hs fs a b ha hb hab
    fun x hx y hy => H x (hau hx) y (hbv hy))) (lt_min hsa hsb)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (κ : Measure F) [κ.IsAddHaarMeasure]

/-- Brunn–Minkowski for arbitrary finite-measure open sets in containment form. -/
theorem open_brunn_minkowski_proved : OpenBrunnMinkowski κ :=
  bm_of_volume_min κ (bm_min_coordinates κ fun _ => bm_volume_min_pi)
end P21481
