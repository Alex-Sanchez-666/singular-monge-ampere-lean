import P21481.PositiveAntitone
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem positive_ae_derivative {f D : ℝ → ℝ}
    (hc : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hr : ∀ v > 0, HasDerivWithinAt f (D v) (Ioi v) v) :
    ∀ᵐ v ∂(volume : Measure ℝ), 0 < v → HasDerivAt f (D v) v := by
  have h (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIcc ((n:ℝ)+1)⁻¹ ((n:ℝ)+1) →
      DifferentiableAt ℝ f x := by
    have hn : 1 ≤ (n:ℝ)+1 := by simp
    have hi : ((n:ℝ)+1)⁻¹ ≤ (n:ℝ)+1 := (inv_le_one_of_one_le₀ hn).trans hn
    exact (hc _ _ (by positivity) hi).ae_differentiableAt
  filter_upwards [ae_all_iff.mpr h] with v hv hpos
  obtain ⟨n,hn⟩ := exists_nat_gt (max v v⁻¹)
  have h1 : v ≤ (n:ℝ)+1 := by linarith [(le_max_left v v⁻¹).trans hn.le]
  have h2 : ((n:ℝ)+1)⁻¹ ≤ v := by
    rw [inv_le_comm₀ (by positivity) hpos]
    linarith [(le_max_right v v⁻¹).trans hn.le]
  have hd := (hv n (Icc_subset_uIcc ⟨h2,h1⟩)).hasDerivAt
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have ht' := (hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp (hr v hpos)
  exact hd.congr_deriv (tendsto_nhds_unique ht ht')

end P21481
