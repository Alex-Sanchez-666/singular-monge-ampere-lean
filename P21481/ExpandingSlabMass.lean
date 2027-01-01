import P21481.Dyadic
import P21481.ScaleMeasure
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem expanding_slab_mass (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ t ≥ (1:ℝ), ∀ A : Set E,
      (∀ x ∈ A, ‖x‖ < B*t ∧ |⟪e,x⟫| ≤ 1) →
      (singularRadialMeasure μ).real A ≤ C*(1+Real.log t) := by
  obtain ⟨C,hC,h⟩ := slab_radial μ he (inv_pos.mpr hB)
  refine ⟨B*C,by positivity,?_⟩
  intro t ht A hA
  have ht' := zero_lt_one.trans_le ht
  have hr := mul_pos hB ht'
  let S := {x : E | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ B⁻¹*t⁻¹}
  have hm : MeasurableSet S :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (show Continuous (fun x : E => ⟪e,x⟫) from
        continuous_const.inner continuous_id).abs continuous_const).measurableSet
  have hfin : singularRadialMeasure μ S ≠ ∞ := by
    have hs : S ⊆ ball (0:E) 1 := fun _ hx => mem_ball_zero_iff.mpr hx.1
    apply ne_top_of_le_ne_top _ (measure_mono hs)
    rw [singularRadialMeasure_ball μ one_pos]
    exact ENNReal.ofReal_ne_top
  have hsub : A ⊆ (B*t) • S := by
    intro x hx
    obtain ⟨hx',he'⟩ := hA x hx
    refine ⟨(B*t)⁻¹ • x,⟨?_,?_⟩,smul_inv_smul₀ hr.ne' x⟩
    · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr,mul_one]
      exact hx'
    rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hr),mul_inv]
    exact mul_le_of_le_one_right (by positivity) he'
  have hi := measureReal_mono (μ:=singularRadialMeasure μ) hsub (by
    rw [radial_smul μ hr hm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  rw [Measure.real,Measure.real,radial_smul μ hr hm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at hi
  have hh := h t⁻¹ ⟨inv_pos.mpr ht',inv_le_one_of_one_le₀ ht⟩
  refine hi.trans ((mul_le_mul_of_nonneg_left hh hr.le).trans_eq ?_)
  rw [div_inv_eq_mul,Real.log_mul (Real.exp_pos _).ne' ht'.ne',Real.log_exp]
  field_simp

end P21481
