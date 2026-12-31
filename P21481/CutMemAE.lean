import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cut_mem_ae (μ : Measure E) {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞) (F : E → E) (hm : Measurable F)
    (S : Set E) (hc : ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ x in S, f (F x) ∂μ) = cutIntegral α R f) :
    ∀ᵐ x ∂μ.restrict S, F x ∈ W := by
  have ho := W.closed_of_finiteDimensional.isOpen_compl
  have ha : ∀ᵐ θ ∂α, θ ∈ W := by
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    apply le_of_not_gt
    intro hp
    obtain ⟨θ,hn,hw,_⟩ := (h.2.2.1 _ ho).mp hp
    exact hn hw
  let g := ((W : Set E)ᶜ).indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator ho.measurableSet
  have he : (∫⁻ x in S, g (F x) ∂μ) = 0 := by
    rw [hc _ hg,cutIntegral,← lintegral_zero (μ := α)]
    apply lintegral_congr_ae
    filter_upwards [ha] with θ hθ
    have hz (t : ℝ) : g (t • θ) = 0 := indicator_of_notMem (notMem_compl_iff.mpr (W.smul_mem t hθ)) _
    simp [hz]
  have hz := (lintegral_eq_zero_iff (show Measurable (fun x => g (F x)) from hg.comp hm)).mp he
  filter_upwards [hz] with x hx
  by_contra hn
  simp [g,hn] at hx

end P21481
