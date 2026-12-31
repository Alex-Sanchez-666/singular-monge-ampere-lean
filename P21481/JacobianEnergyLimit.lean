import P21481.ShiftedInverseLimit
import P21481.InverseTraceLimit
import P21481.AdjointPointwiseLimit
import P21481.ShiftedTraceBound
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

noncomputable def jacobianEnergy (w : ℝ) (J T : E →ₗ[ℝ] E) : ℝ≥0∞ :=
  ENNReal.ofReal w * ENNReal.ofReal
    (LinearMap.trace ℝ E (J.comp (T.comp (LinearMap.adjoint J))))

theorem jacobianEnergy_limit {C L J : E →ₗ[ℝ] E} {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ v, L (C v + δ • v) = v) {ι : Type*} {l : Filter ι}
    {D T A : ι → E →ₗ[ℝ] E} (hp : ∀ i v, 0 ≤ ⟪D i v,v⟫)
    (ht : ∀ i v, T i (D i v + δ • v) = v)
    (hc : ∀ v, Tendsto (fun i => D i v) l (𝓝 (C v)))
    (ha : ∀ v, Tendsto (fun i => A i v) l (𝓝 (J v)))
    {W : ι → ℝ} {w : ℝ} (hw : Tendsto W l (𝓝 w)) :
    Tendsto (fun i => jacobianEnergy (W i) (A i) (T i)) l (𝓝 (jacobianEnergy w J L)) := by
  have hs := inverse_trace_limit (adjoint_pointwise_limit ha) (shifted_inverse_limit hd hl hp ht hc)
  exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hw)
    (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hs) (Or.inr ENNReal.ofReal_ne_top)

theorem jacobianEnergy_bound {C T J : E →ₗ[ℝ] E} {δ K w : ℝ} (hd : 0 < δ)
    (hp : ∀ v, 0 ≤ ⟪C v,v⟫) (ht : ∀ v, T (C v + δ • v) = v)
    (hj : ∀ v, ‖J v‖ ≤ K * ‖v‖) :
    jacobianEnergy w J T ≤ ENNReal.ofReal w *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * (K^2 / δ)) :=
  mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (shifted_trace_bound hd hp ht (adjoint_unit_bound hj))) bot_le

end P21481
