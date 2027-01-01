import P21481.PlaneShell
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_shell_summation {f : ℝ × ℝ → ℝ} {D : ℝ}
    (hi : ∀ t : ℝ, 1 ≤ t → IntegrableOn f (planeBlock (t^4)) (volume.prod volume))
    (hb : ∀ t : ℝ, 1 ≤ t →
      (∫ z in planeShell t, ‖f z‖ ∂volume.prod volume) ≤ D/t) :
    Integrable f ((volume.restrict (Ioi 0)).prod volume) := by
  have ht (n : ℕ) : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h1 (n : ℕ) : IntegrableOn f (planeShell (2^n)) (volume.prod volume) :=
    (hi _ (ht n)).mono_set (plane_shell_subset _)
  have h2 : Summable (fun n : ℕ => D / (2:ℝ)^n) := by
    simp_rw [div_eq_mul_inv,← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left D
  have h3 := integrableOn_iUnion_of_summable_integral_norm h1
    (Summable.of_nonneg_of_le (fun n => integral_nonneg (fun z => norm_nonneg _))
      (fun n => hb _ (ht n)) h2)
  have h4 := h3.mono_set plane_shell_cover
  unfold IntegrableOn at h4
  rw [← Measure.prod_restrict,Measure.restrict_univ] at h4
  exact h4

end
end P21481
