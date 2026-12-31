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

theorem integral_right_derivative {X : Type*} [MeasurableSpace X] (α : Measure X)
    {v : ℝ} (F : ℝ → X → ℝ) (D g : X → ℝ)
    (hi : ∀ t ≥ v, Integrable (F t) α) (hg : Integrable g α)
    (hb : ∀ t > v, ∀ᵐ x ∂α, ‖slope (fun s => F s x) v t‖ ≤ g x)
    (hd : ∀ᵐ x ∂α, HasDerivWithinAt (fun s => F s x) (D x) (Ioi v) v) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂α) (∫ x, D x ∂α) (Ioi v) v := by
  let G := fun t x => slope (fun s => F s x) v t
  have hm : ∀ᶠ t in 𝓝[>] v, AEStronglyMeasurable (G t) α := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [G,slope_def_field]
    exact (((hi t (le_of_lt ht)).sub (hi v le_rfl)).div_const _).aestronglyMeasurable
  have hl : ∀ᵐ x ∂α, Tendsto (fun t => G t x) (𝓝[>] v) (𝓝 (D x)) := by
    filter_upwards [hd] with x hx
    exact (hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp hx
  have he : ∀ᶠ t in 𝓝[>] v, ∀ᵐ x ∂α, ‖G t x‖ ≤ g x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb t ht
  rw [hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)]
  apply (tendsto_integral_filter_of_dominated_convergence g hm he hg hl).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [G,slope_def_field,integral_div,integral_sub (hi t (le_of_lt ht)) (hi v le_rfl)]

end P21481
