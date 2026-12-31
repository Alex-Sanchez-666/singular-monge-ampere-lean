import P21481.JacobianEnergyLimit
import P21481.ApproximateVariance
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- A pointwise second-order expansion can be used separately at each point.
Only the approximating energies need to be measurable. -/
theorem variance_of_approximate_energies {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : ℕ → E → X → ℝ≥0∞} {f : E → X → ℝ≥0∞}
    {W : ℕ → X → ℝ} {w : X → ℝ} {B H : X → ℝ≥0∞} {δ K : ℝ} (hd : 0 < δ)
    {D T A : ℕ → X → E →ₗ[ℝ] E} {J : X → E →ₗ[ℝ] E}
    (hm : ∀ n a, AEMeasurable (F n a) μ)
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
    (hf : ∀ᵐ x ∂μ, ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → E) (p : E),
      Tendsto a atTop (𝓝 p) → Tendsto (fun n => F (φ n) (a n) x) atTop (𝓝 (f p x)))
    {S : Set E} (hk : IsCompact S)
    (hl : ∀ n, ∃ a ∈ S, (∫⁻ x, F n a x ∂μ) ≤
      ∫⁻ x, jacobianEnergy (W n x) (A n x) (T n x) ∂μ) :
    ∃ p : E, (∫⁻ x, f p x ∂μ) ≤ ∫⁻ x, B x ∂μ := by
  refine approximate_variance μ hm hg ?_ hi ?_ hf hk hl
  · intro n
    filter_upwards [hdata] with x hx
    obtain ⟨hp,ht,hk',hh⟩ := hx n
    exact (jacobianEnergy_bound hd hp ht hk').trans hh
  · filter_upwards [hdata,he] with x hx hy
    obtain ⟨hw,ha,C,L,hl',hc,hb⟩ := hy
    exact ⟨_,hb,jacobianEnergy_limit hd hl' (fun n => (hx n).1)
      (fun n => (hx n).2.1) hc ha hw⟩

end P21481
