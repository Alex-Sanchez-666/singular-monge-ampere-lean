import P21481.OrthogonalHaarIntegral
import P21481.OrthogonalFiberIntegral
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_density_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) [Nontrivial V] (ν : Measure V) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, ∀ g : V → ℝ≥0∞, Measurable g →
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (1-(Module.finrank ℝ E : ℝ))) *
        g (V.orthogonalProjectionOnto x) ∂μ) =
      c * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ (1-(Module.finrank ℝ V : ℝ))) * g v ∂ν := by
  let κ : Measure Vᗮ := addHaar
  obtain ⟨e,he⟩ : ∃ e : V, ‖e‖ = 1 := exists_norm_eq V zero_le_one
  obtain ⟨c,hc⟩ := orthogonal_haar_integral μ V ν κ
  let t := 1-(Module.finrank ℝ E : ℝ)
  let s := 1-(Module.finrank ℝ V : ℝ)
  let J := ∫⁻ w : Vᗮ, ENNReal.ofReal (‖(e:E)+(w:E)‖ ^ t) ∂κ
  refine ⟨c*J,?_⟩
  intro g hg
  have h₁ : Measurable (fun x : E => ENNReal.ofReal (‖x‖ ^ t) *
      g (V.orthogonalProjectionOnto x)) :=
    (measurable_norm.pow_const t).ennreal_ofReal.mul
      (hg.comp V.orthogonalProjectionOnto.continuous.measurable)
  have h₂ : Measurable (fun v : V => ENNReal.ofReal (‖v‖ ^ s) * g v) :=
    (measurable_norm.pow_const s).ennreal_ofReal.mul hg
  rw [hc _ h₁,mul_assoc c J,← lintegral_const_mul J h₂]
  apply congrArg (c * ·)
  apply lintegral_congr_ae
  have hn : ∀ᵐ v : V ∂ν, v ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with v hv
  have hp (w : Vᗮ) : V.orthogonalProjectionOnto ((v:E)+(w:E)) = v := by
    rw [map_add,V.orthogonalProjectionOnto_mem_subspace_eq_self,
      V.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property,add_zero]
  simp_rw [hp]
  have hm : Measurable (fun w : Vᗮ => ENNReal.ofReal (‖(v:E)+(w:E)‖ ^ t)) :=
    ((measurable_const.add measurable_subtype_coe).norm.pow_const t).ennreal_ofReal
  rw [lintegral_mul_const _ hm,orthogonal_fiber_integral V κ e he v hv]
  change (ENNReal.ofReal (‖v‖ ^ s) * J) * g v = _
  rw [mul_comm _ J,mul_assoc]
end P21481
