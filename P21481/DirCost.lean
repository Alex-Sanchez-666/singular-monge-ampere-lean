import P21481.DirTrace
import P21481.DirDualLipschitz
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)

def DirAdmissible (L : ℝ≥0) (h : E → ℝ) : Prop :=
  (∀ y, 0 ≤ h y) ∧ LipschitzWith L h ∧ Integrable h μ

noncomputable def dirCost (K : Set E) (h : E → ℝ) : ℝ :=
  (∫ y, h y ∂μ) + ∫ x in K, dirPrimal K h x ∂ν

noncomputable def dirExcess (K : Set E) (u : E → ℝ) : E → ℝ :=
  fun y => openConjugate K u y - dirSupport K y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_excess_lipschitz (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hb : ∀ x ∈ K, ‖x‖ ≤ L) :
    LipschitzWith (L+L) (dirExcess K u) :=
  (dir_dual_lipschitz hk hne hu hb).sub
    (dir_dual_lipschitz hk hne (u:=fun _ => 0) continuousOn_const hb)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_excess_primal_le (hk : IsCompact K) (hn : ∀ y, 0 ≤ h y)
    (y : E) (hne : K.Nonempty) : dirExcess K (dirPrimal K h) y ≤ h y := by
  rw [dirExcess,sub_le_iff_le_add]
  have : Nonempty K := hne.to_subtype
  apply ciSup_le
  intro x
  linarith [dir_plane_le hk hn x.property y]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_primal_excess_le (hk : IsCompact K) (hu : ContinuousOn u K)
    {x : E} (hx : x ∈ K) : dirPrimal K (dirExcess K u) x ≤ u x := by
  apply ciSup_le
  intro y
  unfold dirExcess
  linarith [open_conjugate_lower (dir_finite hk hu) y hx]

theorem dir_excess_integrable [Nontrivial E] (hk : IsCompact K) (hne : K.Nonempty)
    (hn : ∀ y, 0 ≤ h y) (hi : Integrable h μ)
    (hu : ContinuousOn (dirPrimal K h) K)
    (hz : ∀ x ∈ K, x ∉ interior K → dirPrimal K h x = 0) :
    Integrable (dirExcess K (dirPrimal K h)) μ := by
  have hc : Continuous (dirExcess K (dirPrimal K h)) :=
    (dir_dual_continuous hk hne hu).sub
      (dir_dual_continuous hk hne (u:=fun _ => 0) continuousOn_const)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with y
  have hp : 0 ≤ dirExcess K (dirPrimal K h) y :=
    sub_nonneg.mpr (dir_excess_nonneg hk hne hu hz y)
  rw [Real.norm_of_nonneg hp]
  exact dir_excess_primal_le hk hn y hne
end P21481
