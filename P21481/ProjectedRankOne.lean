import P21481.TwoPoleLine
import P21481.LineHaarFactor
import P21481.CancelChart
import P21481.AdjointScaledRestriction
import P21481.RankOneDirections
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

theorem projected_rank_one (Q : E →L[ℝ] E) (hQ : ‖Q‖ = 1)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (hk : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1)
    {e : E} (he : ‖e‖ = 1) (hq : ∀ x, ⟪e,Q x⟫ • e = Q x)
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure]
    (T : LinearMap.range Q.toLinearMap ≃ₗ[ℝ] LinearMap.range Q.toLinearMap)
    {a : ℝ} (ht : ∀ z : LinearMap.range Q.toLinearMap, (T z:E) = a • Q z)
    (ξ : Measure (LinearMap.range Q.toLinearMap)) {m : ℝ} (hm : 0 < m)
    (hξ : ξ.map (fun z => (LinearMap.adjoint T.toLinearMap z : E)) =
      ENNReal.ofReal m • twoPoleLaw e) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ξ = d • ν := by
  let W := LinearMap.range Q.toLinearMap
  have hmem : e ∈ W := by
    have hn : e ∈ {x : E | x ∈ LinearMap.range Q.toLinearMap ∧ ‖x‖ = 1} := by
      rw [rank_one_directions Q hQ he hq]
      simp
    exact hn.1
  let p := T.symm ⟨e,hmem⟩
  have hp : (T p : E) = e := by simp [p]
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz,map_zero,Submodule.coe_zero] at hp
    rw [← hp,norm_zero] at he
    exact zero_ne_one he
  obtain ⟨c,hc,hf,hc'⟩ := line_haar_factor ν hk hp'
  let b := ENNReal.ofReal m * (2:ℝ≥0∞)⁻¹
  have hb : 0 < b := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' (by norm_num)
  have hb' : b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  refine ⟨b*c,ENNReal.mul_pos hb.ne' hc.ne',ENNReal.mul_ne_top hb' hf,cancel_chart W T ?_⟩
  have hT : Measurable (fun z : W => (T z:E)) :=
    (continuous_subtype_val.comp T.toLinearMap.continuous_of_finiteDimensional).measurable
  rw [adjoint_scaled_restriction Q hs W T a ht,two_pole_line,smul_smul] at hξ
  rw [← smul_smul,← hc',Measure.map_smul b hT.aemeasurable,
    Measure.map_map hT (show Measurable (fun t : ℝ => t • p) by fun_prop)]
  have heq : (fun z : W => (T z:E)) ∘ (fun t : ℝ => t • p) = (fun t : ℝ => t • e) := by
    funext t
    rw [Function.comp_apply,map_smul,Submodule.coe_smul,hp]
  rw [heq]
  exact hξ

end P21481
