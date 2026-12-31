import P21481.NormalizeDensity
import P21481.NormalizedPreliminary
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal Pointwise

theorem restore_linear_bound {d : ℕ} (hd : 0 < d) {b C ε ω : ℝ} (hb : 0 < b)
    {v : E → ℝ} :
    let W := modelRadial (E := E) d ω
    let κ := 1+(d:ℝ)⁻¹
    (∀ x : E, x ≠ 0 → ∀ q ∈ slopes univ v x,
      |v x - W x| / ‖x‖^κ + ‖q-gradient W x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*ε) →
    ∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ (b • v) x,
      |(b • v) x - (b • W) x| / ‖x‖^κ +
        ‖p-gradient (b • W) x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*b*ε := by
  intro W κ h x hx p hp
  have hg : gradient (b • W) x = b • gradient W x := by
    have hh := (model_gradient hd ω hx).differentiableAt.hasFDerivAt.const_smul b
    unfold gradient W
    rw [hh.fderiv,map_smul]
  have hq : b⁻¹ • p ∈ slopes univ v x :=
    (scaled_support_iff hb).mp (by rwa [smul_inv_smul₀ hb.ne'])
  have he := mul_le_mul_of_nonneg_left (h x hx _ hq) hb.le
  rw [mul_add,← mul_div_assoc,← mul_div_assoc] at he
  have hn := norm_smul b (b⁻¹ • p - gradient W x)
  rw [smul_sub,smul_inv_smul₀ hb.ne',Real.norm_of_nonneg hb.le] at hn
  rw [← hn,show b * |v x - W x| = |b * v x - b * W x| by
    rw [← mul_sub,abs_mul,abs_of_pos hb]] at he
  rw [hg,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact he.trans_eq (by ring)

theorem restore_section_loss [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {v : E → ℝ} {b α : ℝ} (hb : 0 < b)
    (h : ∃ B > (0:ℝ), ∀ᶠ s in atTop, μ.real (sectionAt univ v s) ≤ B*s^α) :
    ∃ C > (0:ℝ), ∀ᶠ s in atTop, μ.real (sectionAt univ (b • v) s) ≤ C*s^α := by
  obtain ⟨B,hB,hv⟩ := h
  refine ⟨b^Module.finrank ℝ E * B / b^α,by positivity,?_⟩
  have ht : Tendsto (fun s => s/b) atTop atTop := tendsto_id.atTop_div_const hb
  filter_upwards [ht.eventually hv,eventually_ge_atTop (0:ℝ)] with s hs hs'
  rw [scaled_section hb,measureReal_def,μ.addHaar_smul_of_nonneg hb.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  apply (mul_le_mul_of_nonneg_left hs (pow_pos hb (Module.finrank ℝ E)).le).trans_eq
  rw [Real.div_rpow hs' hb.le]
  ring

end P21481
