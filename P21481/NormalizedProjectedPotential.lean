import P21481.NormalizeDensity
import P21481.FullEpigraphSection
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_projected_potential (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : E → ℝ} (hf : FiniteConjugate univ G)
    {c d : ℝ≥0∞} (hc : 0 < c) (hc' : c ≠ ∞) (hd : 0 < d) (hd' : d ≠ ∞) :
    let F := openConjugate univ G
    F 0 = 0 → (∀ x, 0 ≤ F x) →
    (∀ S, MeasurableSet S → c * μ (slopeImage univ F S) =
      d * singularRadialMeasure μ S) →
    ∃ b > (0:ℝ), ∃ u : EntirePotential μ, u.Pinched 0 ∧ F = b • u.f := by
  intro F h0 hn hm
  let D := (d/c).toReal
  have hfin : d/c ≠ ∞ := ENNReal.div_ne_top hd' hc.ne'
  have hD : 0 < D := ENNReal.toReal_pos (ENNReal.div_pos hd.ne' hc').ne' hfin
  let ν := ENNReal.ofReal D • singularRadialMeasure μ
  have hν (S) (hs : MeasurableSet S) : ν S = μ (slopeImage univ F S) := by
    unfold ν D
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_toReal hfin]
    have heq : c * (d / c * singularRadialMeasure μ S) = c * μ (slopeImage univ F S) := by
      rw [← mul_assoc,mul_comm c,ENNReal.div_mul_cancel hc.ne' hc',hm S hs]
    exact le_antisymm ((ENNReal.mul_le_mul_iff_right hc.ne' hc').mp heq.le)
      ((ENNReal.mul_le_mul_iff_right hc.ne' hc').mp heq.ge)
  let v : EntirePotential μ := ⟨F,ν,open_conjugate_convex hf univ_nonempty,hn,h0,hν⟩
  have hp : v.PinchedAt D 0 := by
    intro S _
    simp [v,ν,Measure.smul_apply]
  have hpos := Module.finrank_pos (R:=ℝ) (M:=E)
  have hb : 0 < D^((Module.finrank ℝ E:ℝ)⁻¹) := by positivity
  exact ⟨_,hb,normalize_density hb (Real.rpow_inv_natCast_pow hD.le hpos.ne') hp⟩

end P21481
