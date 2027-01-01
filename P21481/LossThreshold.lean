import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem loss_threshold {V : ℝ → ℝ} {B γ ξ ε : ℝ} (hx : 0 < ξ) (he : 0 < ε)
    (hv : ∀ᶠ t : ℝ in atTop, V t ≤ B*t^(γ-ξ)) :
    ∃ s > (0:ℝ), ∀ t ≥ s, V t ≤ ε*t^γ := by
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (hv.and ((tendsto_rpow_atTop hx).eventually (eventually_ge_atTop (B/ε))))
  refine ⟨max s 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro t ht
  obtain ⟨hu,hl⟩ := hs t (le_trans (le_max_left _ _) ht)
  have ht' : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
  refine hu.trans ?_
  rw [Real.rpow_sub ht',← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h := (div_le_iff₀ he).mp hl
  convert mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos ht' γ).le using 1
  ring

end P21481
