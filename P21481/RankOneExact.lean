import P21481.UnitRayMeasure
import P21481.QuadraticOfLinearSupport
import P21481.ModelRadial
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

theorem rank_one_exact (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 1) (u : EntirePotential μ) (hp : u.Pinched 0)
    (hz : slopes univ u.f 0 = {0}) (hs : univ ⊆ slopeImage univ u.f univ) :
    u.f = modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) := by
  let a := (μ.real (ball (0:E) 1))⁻¹
  have hm (S : Set E) (hS : MeasurableSet S) :
      μ (slopeImage univ u.f S) = ENNReal.ofReal a * μ S := by
    have h := hp S hS
    simp only [sub_zero,add_zero,ENNReal.ofReal_one,one_mul] at h
    rw [← u.mass S hS,le_antisymm h.2 h.1]
    simp only [singularRadialMeasure,hd,Nat.cast_one,one_mul,sub_self,Real.rpow_zero,mul_one,
      withDensity_const,Measure.smul_apply,smul_eq_mul,a]
  have h0 : (0:E) ∈ slopes univ u.f 0 := by simp [hz]
  have hl (x : E) : a • x ∈ slopes univ u.f x := by
    by_cases hx : x = 0
    · simpa [hx] using h0
    obtain ⟨p,hp'⟩ := slopes_nonempty isOpen_univ u.convex (mem_univ x)
    obtain ⟨b,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hd p
    obtain ⟨hb,hsub,hsup⟩ := line_slope_interval hd hx h0 hs hp'
    obtain ⟨hm',hpos,hfin⟩ := unit_ray_measure μ hd hx
    have he : ENNReal.ofReal a * μ (unitRay x) = μ (b • unitRay x) := by
      refine le_antisymm ?_ ((measure_mono hsup).trans (hm _ hm').le)
      have h := measure_mono (μ:=μ) hsub
      rw [hm _ ((hm'.diff (measurableSet_singleton _)).diff (measurableSet_singleton _)),
        measure_sdiff_null (measure_singleton x),measure_sdiff_null (measure_singleton (0:E))] at h
      exact h
    rw [μ.addHaar_smul_of_nonneg hb,hd,pow_one] at he
    have hab : a = b := by
      have ht := congrArg ENNReal.toReal he
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold a; positivity),
        ENNReal.toReal_ofReal hb] at ht
      exact mul_right_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin).ne' ht
    rwa [hab]
  funext x
  rw [quadratic_of_linear_support u.zero hl x]
  simp [modelRadial,hd,a,show (1:ℝ)+1 = 2 by norm_num]

end P21481
