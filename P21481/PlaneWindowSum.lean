import P21481.PlaneShellSummation
open MeasureTheory Set Filter
namespace P21481

theorem plane_window_sum {f : ℝ → ℝ} {D : ℝ} {s : ℕ → Set ℝ}
    (hm : ∀ n, MeasurableSet (s n)) (hu : (⋃ n, s n) = univ)
    (hi : ∀ n, IntegrableOn f (s n))
    (hb : ∀ n, (∫ p in s n, ‖f p‖) ≤ D/(2:ℝ)^n) :
    Integrable f ∧ (∫ p, ‖f p‖) ≤ 2*D := by
  have hs : HasSum (fun n : ℕ => D/(2:ℝ)^n) (2*D) := by
    simp_rw [div_eq_mul_inv,← inv_pow]
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left D using 1
    ring
  have hi' := integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb hs.summable)
  rw [hu,integrableOn_univ] at hi'
  have ht := hasSum_integral_iUnion (MeasurableSet.disjointed hm)
    (disjoint_disjointed s) (hi'.norm.integrableOn)
  rw [iUnion_disjointed,hu,setIntegral_univ] at ht
  refine ⟨hi',hasSum_le (fun n => ?_) ht hs⟩
  apply le_trans _ (hb n)
  exact setIntegral_mono_set (hi n).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (fun _ h => disjointed_subset s n h))
end P21481
