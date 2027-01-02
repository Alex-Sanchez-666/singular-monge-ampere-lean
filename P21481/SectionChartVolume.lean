import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_chart_height_volume [Nontrivial E] (L : E ≃ₗ[ℝ] E) (c : E)
    (D : Set E) (hh : 0 < h) :
    let d := (Module.finrank ℝ E:ℝ)
    let t := volumeFactor L ^ (2/d)
    μ.real (cutChart L c '' D) * h ^ (d/2) = μ.real D * (t*h) ^ (d/2) := by
  intro d t
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E))
  have hL := volumeFactor_pos L
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ (d/2) = volumeFactor L := by
    unfold t
    rw [← Real.rpow_mul hL.le,show 2/d*(d/2) = 1 by field_simp,Real.rpow_one]
  rw [measureReal_def,cut_chart_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal hL.le,
    Real.mul_rpow ht.le hh.le,he,measureReal_def]
  ring

theorem section_volume_ratio {v w l H m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hv : 0 ≤ v) (hh : 0 ≤ H) (hlo : m ≤ w) (hhi : w ≤ M)
    {a b : ℝ} (ha : a ≤ l) (hb : l ≤ b) (he : l * H = v * w) :
    a/M * H ≤ v ∧ v ≤ b/m * H := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hM,le_div_iff₀ hm]
  constructor
  · exact (mul_le_mul_of_nonneg_right ha hh).trans (he.le.trans
      (mul_le_mul_of_nonneg_left hhi hv))
  exact (mul_le_mul_of_nonneg_left hlo hv).trans (he.ge.trans
    (mul_le_mul_of_nonneg_right hb hh))
end P21481
