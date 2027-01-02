import P21481.SchauderRadiusIdentity
import P21481.SchauderCrossTransfer
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {B : E →L[ℝ] E} {L : (E →L[ℝ] E) →L[ℝ] ℝ}

theorem schRadius_transfer {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫)
    (ht : L B = (Module.finrank ℝ E : ℝ))
    (hq : ∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫)
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v)
    (hp : 0 < ∫ v, schProfile c B v ∂μ) {x : E} {u : E → ℝ}
    (hu : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w) :
    let k := fun z => schPotential c B (r⁻¹ • (z-x))
    let A := -r / (2*c*(r^Module.finrank ℝ E * ∫ v, schProfile c B v ∂μ))
    (∫ w, deriv (fun t => schDilation μ (schProfile c B) x t w) r •
      fderiv ℝ (gradient u) w ∂μ) =
      A • ∫ w, L (fderiv ℝ (gradient u) w) • fderiv ℝ (gradient k) w ∂μ := by
  intro k A
  have hk : ContDiff ℝ 3 k := ((schPotential_smooth c B).of_le (by norm_num)).comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have he (w : E) : deriv (fun t => schDilation μ (schProfile c B) x t w) r =
      A * L (fderiv ℝ (gradient k) w) := (schRadius_identity μ hc hr hs ht hq hp x w).deriv
  simp_rw [he,mul_smul]
  rw [integral_smul,schCross_transfer μ hk (schPull_support (schPotential_zero hl) x hr) hu L]

end P21481
