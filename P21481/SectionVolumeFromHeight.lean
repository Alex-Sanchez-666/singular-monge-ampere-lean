import P21481.EntirePotential
import P21481.SectionFunctionalBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem section_volume_mono (u : EntirePotential μ) {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    μ.real (sectionAt univ u.f s) ≤ μ.real (sectionAt univ u.f r) := by
  have hk := (entireSection u.convex u.nonneg r).isCompact
  rw [entireSection_coe _ _ (hs.trans_le hr)] at hk
  exact ENNReal.toReal_mono hk.measure_lt_top.ne (measure_mono (sectionAt_mono hr))

theorem section_volume_from_height (u : EntirePotential μ) {γ : ℝ} (hg : 0 ≤ γ)
    (he : γ = 1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹) {s : ℝ} (hs : 0 < s) :
    μ.real (sectionAt univ u.f s) ≤
      ((1+γ)*(1/2:ℝ)^(Module.finrank ℝ E+1))⁻¹ * (u.P s * s^γ) := by
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  let c := (1+γ)*(1/2:ℝ)^(Module.finrank ℝ E+1)
  have hp : 0 < c := by unfold c; positivity
  have h : c * (μ.real (sectionAt univ u.f s) / s^γ) ≤ u.P s := by
    have h := (section_functional_bounds μ u.nonneg hs
      (entireSection_coe u.convex u.nonneg hs) u.mass β hg).1
    rw [entireSection_coe _ _ hs] at h
    subst γ
    exact h
  rw [le_inv_mul_iff₀ hp]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < s^γ)] at h
  exact h

end P21481
