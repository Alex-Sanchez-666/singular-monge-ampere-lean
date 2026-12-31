import P21481.HeightSecantBracket
import P21481.AngularLeOfAE
import P21481.PowerRatioConstant
import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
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

omit [BorelSpace E] in
theorem angular_power_ratio {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (B : ℝ → NonemptyCompacts E)
    (hc : ∀ θ, ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0))
    {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ v ∈ Ico a b, ∀ᵐ θ ∂α,
      0 < (supportRadius B v θ).toReal ∧ heightRatio B β v θ = 1)
    {θ : E} (hw : θ ∈ W) (hn : ‖θ‖ = 1) :
    bodyGain (B b) θ 0 / b ^ β = bodyGain (B a) θ 0 / a ^ β := by
  refine power_ratio_constant (H := fun t => bodyGain (B t) θ 0) ha hab
    ((hc θ).continuousOn isOpen_Ioi) ?_
  intro s hs t ht hst
  let F := fun x => (bodyGain (B t) x 0 - bodyGain (B s) x 0) / (t-s)
  let G := fun w x => β * bodyGain (B w) x 0 / w
  have hF : Continuous F := ((bodyGain_rank_continuous _ _).sub
    (bodyGain_rank_continuous _ _)).div_const _
  have hG (w : ℝ) : Continuous (G w) :=
    (continuous_const.mul (bodyGain_rank_continuous _ _)).div_const _
  have hu : ∀ᵐ x ∂α, G t x ≤ F x ∧ F x ≤ G s x := by
    filter_upwards [he s hs,he t ht] with x hx hy
    exact height_secant_bracket (hc x) (ha.trans_le hs.1) hst
      (support_deriv_of_ratio (ha.trans_le hs.1) hx.1 hx.2)
      (support_deriv_of_ratio (ha.trans_le ht.1) hy.1 hy.2)
  exact ⟨angular_le_of_ae h (hG t) hF (hu.mono fun _ hx => hx.1) hw hn,
    angular_le_of_ae h hF (hG s) (hu.mono fun _ hx => hx.2) hw hn⟩

end P21481
