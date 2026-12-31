import P21481.VarianceOfApproximateEnergies
import P21481.MovingLossLimit
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Variance passage for bounded approximating tests, with varying densities,
Jacobians and Hessians. The centers of the approximating tests need not converge. -/
theorem bounded_variance_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Z : ℕ → X → E} {z : X → E} {R : ℝ} (hr : 0 ≤ R)
    (hz : ∀ n, ∀ᵐ x ∂μ, ‖Z n x‖ ≤ R)
    (hzlim : ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 (z x)))
    {W : ℕ → X → ℝ} {w : X → ℝ} {B H : X → ℝ≥0∞} {δ K : ℝ} (hd : 0 < δ)
    {D T A : ℕ → X → E →ₗ[ℝ] E} {J : X → E →ₗ[ℝ] E}
    (hm : ∀ n (a : E), AEMeasurable (fun x => ENNReal.ofReal (W n x) *
      ENNReal.ofReal (‖Z n x - a‖^2)) μ)
    (hg : ∀ n, Measurable fun x => jacobianEnergy (W n x) (A n x) (T n x))
    (hi : (∫⁻ x, H x ∂μ) ≠ ∞)
    (hdata : ∀ᵐ x ∂μ, ∀ n,
      (∀ v, 0 ≤ ⟪D n x v,v⟫) ∧ (∀ v, T n x (D n x v + δ • v) = v) ∧
      (∀ v, ‖A n x v‖ ≤ K * ‖v‖) ∧
      ENNReal.ofReal (W n x) * ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * (K^2 / δ)) ≤ H x)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => W n x) atTop (𝓝 (w x)) ∧
      (∀ v, Tendsto (fun n => A n x v) atTop (𝓝 (J x v))) ∧
      ∃ C L : E →ₗ[ℝ] E, (∀ v, L (C v + δ • v) = v) ∧
        (∀ v, Tendsto (fun n => D n x v) atTop (𝓝 (C v))) ∧ jacobianEnergy (w x) (J x) L ≤ B x)
    (hl : ∀ n, ∃ a : E, (∫⁻ x, ENNReal.ofReal (W n x) *
      ENNReal.ofReal (‖Z n x - a‖^2) ∂μ) ≤
      ∫⁻ x, jacobianEnergy (W n x) (A n x) (T n x) ∂μ) :
    ∃ p : E, (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (‖z x - p‖^2) ∂μ) ≤
      ∫⁻ x, B x ∂μ := by
  refine variance_of_approximate_energies μ
    (W := W) (w := w) (J := J) (D := D) (T := T) (A := A) (K := K) (H := H)
    (F := fun n a x => ENNReal.ofReal (W n x) * ENNReal.ofReal (‖Z n x - a‖^2))
    (f := fun p x => ENNReal.ofReal (w x) * ENNReal.ofReal (‖z x - p‖^2))
    hd hm hg hi hdata he ?_ (isCompact_closedBall (0:E) (2*R)) ?_
  · filter_upwards [he,hzlim] with x hx hx'
    intro φ hφ a p ha
    exact moving_loss_limit (W := fun n => W n x) (Z := fun n => Z n x) hx.1 hx' φ hφ a p ha
  · intro n
    obtain ⟨a,ha⟩ := hl n
    refine ⟨_,clipCenter_mem hr a,le_trans ?_ ha⟩
    apply lintegral_mono_ae
    filter_upwards [hz n] with x hx
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (clipCenter_le hx a)) bot_le

end P21481
