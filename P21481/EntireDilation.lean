import P21481.TangentScale
import P21481.LocalPinchedModel
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem entire_dilation (μ : Measure E) [μ.IsAddHaarMeasure] {u : EntirePotential μ}
    {ε r : ℝ} (hu : u.Pinched ε) (hr : 0 < r) :
    ∃ v : EntirePotential μ, v.Pinched ε ∧ v.f = tangentScale (Module.finrank ℝ E) r u.f := by
  let d := Module.finrank ℝ E
  let f := tangentScale d r u.f
  let ν := (ENNReal.ofReal (r^d))⁻¹ • u.ν.map (fun x => (r^d)⁻¹ • x)
  have hp : 0 < r^d := pow_pos hr _
  have hv (A : Set E) (hA : MeasurableSet A) :
      ENNReal.ofReal (r^d) * ν A = u.ν ((r^d) • A) := by
    have hpre : (fun x : E => (r^d)⁻¹ • x) ⁻¹' A = (r^d) • A := by
      ext x
      constructor
      · exact fun hx => ⟨(r^d)⁻¹ • x,hx,smul_inv_smul₀ hp.ne' x⟩
      rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,inv_smul_smul₀ hp.ne'] using hy
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply
      (measurable_const_smul _) hA,hpre,← mul_assoc,ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul]
  have hc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [f,tangentScale,smul_add,smul_eq_mul,smul_comm (r^d) a,smul_comm (r^d) b,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (u.convex.2 (mem_univ _) (mem_univ _) ha hb hab)
      (by positivity)
  have hm (A : Set E) (hA : MeasurableSet A) : ν A = μ (slopeImage univ f A) := by
    have he := hv A hA
    have hme : MeasurableSet ((r^d) • A) :=
      (Homeomorph.smulOfNeZero _ hp.ne').measurableEmbedding.measurableSet_image.mpr hA
    rw [u.mass _ hme,← tangent_slope_image hr,μ.addHaar_smul_of_nonneg hr.le] at he
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp he.le |>.antisymm
      ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp he.ge)
  let v : EntirePotential μ := ⟨f,ν,hc,fun _ => div_nonneg (u.nonneg _) (by positivity),
    by simp [f,tangentScale,u.zero],hm⟩
  refine ⟨v,?_,rfl⟩
  intro A hA
  have hme : MeasurableSet ((r^d) • A) :=
    (Homeomorph.smulOfNeZero _ hp.ne').measurableEmbedding.measurableSet_image.mpr hA
  have h := hu _ hme
  rw [radial_smul μ hp hA,← hv A hA,mul_left_comm (ENNReal.ofReal (1-ε)),
    mul_left_comm (ENNReal.ofReal (1+ε))] at h
  exact ⟨(ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.1,
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.2⟩

end P21481
