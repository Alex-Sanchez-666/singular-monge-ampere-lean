import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_expand {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun R : ℝ => ∫ p in Icc (-R) R, f p) atTop (𝓝 (∫ p, f p)) := by
  have hm : Monotone (fun R : ℝ => Icc (-R) R) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have he : (⋃ R : ℝ, Icc (-R) R) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨|p|,neg_abs_le p,le_abs_self p⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hi.integrableOn
  rw [he,setIntegral_univ] at ht
  exact ht

theorem plane_expand_strip {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hi : Integrable (Function.uncurry f) ((volume.restrict (Icc a b)).prod volume)) :
    Tendsto (fun R : ℝ => ∫ y in Icc a b, ∫ p in Icc (-R) R, f y p) atTop
      (𝓝 (∫ y in Icc a b, ∫ p, f y p)) := by
  rw [integral_integral_swap hi]
  have h : Integrable (fun p => ∫ y in Icc a b, f y p) := hi.integral_prod_right
  refine (plane_expand h).congr' (Eventually.of_forall fun R => ?_)
  have hr : Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-R) R))) := by
    refine hi.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact (integral_integral_swap hr).symm

end
end P21481
