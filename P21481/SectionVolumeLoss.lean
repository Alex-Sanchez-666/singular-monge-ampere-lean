import P21481.SectionVolumeFromHeight
import P21481.GeometricInterpolation
import P21481.LossExponent
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem section_volume_loss (u : EntirePotential μ) {γ ξ A b H t : ℝ}
    (hg : 0 < γ) (he : γ = 1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹)
    (hx : ξ < γ) (ha : 1 < A) (hb : 0 < b) (hb' : b < 1) (hH : 0 < H)
    (hl : b * A^ξ ≤ 1) (hs : ∀ s > 0, u.P s ≤ H → u.P (A*s) ≤ b*u.P s)
    (ht : 0 < t) (h : u.P t ≤ H) :
    ∃ C > (0:ℝ), ∀ s ≥ t, μ.real (sectionAt univ u.f s) ≤ C*s^(γ-ξ) := by
  let c := ((1+γ)*(1/2:ℝ)^(Module.finrank ℝ E+1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have ha' := zero_lt_one.trans ha
  refine ⟨(c*H*t^ξ)*A^(γ-ξ),by positivity,
    geometric_interpolation ha ht (by positivity : 0 < c*H*t^ξ) (sub_nonneg.mpr hx.le)
      (fun _ hs' _ hr => section_volume_mono u (ht.trans_le hs') hr) ?_⟩
  intro n
  have hdec := forward_height_decay ha' hb.le hb'.le hH.le hs ht h n
  have hl' := geometric_loss (γ := γ) ha' hb ht hl n
  calc
    _ ≤ c * (u.P (A^n*t) * (A^n*t)^γ) :=
      section_volume_from_height u hg.le he (by positivity)
    _ ≤ c * ((b^n*H) * (A^n*t)^γ) := by gcongr
    _ = (c*H) * (b^n * (A^n*t)^γ) := by ring
    _ ≤ (c*H) * (t^ξ * (A^n*t)^(γ-ξ)) := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = _ := by ring

end P21481
