import P21481.SchauderScaledEstimate
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

theorem schauder_half_of_unit (hm : SchauderUnit E) : InteriorSchauderHalf E := by
  intro a K N ha hK hN
  obtain ⟨C,hC,he⟩ := schauder_scaled_estimate hm ha hK hN
  refine ⟨1+2*C,by positivity,?_⟩
  intro x s hs u L J hJ hu y hy
  obtain ⟨hg,hh,_⟩ := he x s hs u L J hJ hu y hy
  have hb := (hu y (ball_subset_ball (half_le_self hs.le) hy)).2.1
  linarith

theorem schauder_modulus_of_unit (hm : SchauderUnit E) : InteriorSchauderModulus E := by
  intro a K N s ha hK hN hs
  obtain ⟨C,hC,he⟩ := schauder_scaled_estimate hm ha hK hN
  let B := C/s + C/s^2 + C/(s^2 * Real.sqrt s)
  have h1 : C/s ≤ B := by
    unfold B
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ C/s^2)).trans (le_add_of_nonneg_right (by positivity))
  have h2 : C/s^2 ≤ B := by
    unfold B
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ C/s)).trans (le_add_of_nonneg_right (by positivity))
  have h3 : C/(s^2 * Real.sqrt s) ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro x u L J hJ hu y hy
  obtain ⟨hg,hh,hz⟩ := he x s hs u L J hJ hu y hy
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right h1 hJ),
    le_trans ?_ (mul_le_mul_of_nonneg_right h2 hJ),?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]
    exact hg
  · rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hs),mul_comm]
    exact hh
  intro z h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hJ)
    (Real.sqrt_nonneg _))
  have h' := hz z h
  rw [Real.sqrt_div (norm_nonneg _),← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.2 hs)] at h'
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem schauder_unit_iff : SchauderUnit E ↔ InteriorSchauderModulus E :=
  ⟨schauder_modulus_of_unit,schauder_unit_of_modulus⟩

theorem schauder_half_of_modulus (hm : InteriorSchauderModulus E) : InteriorSchauderHalf E :=
  schauder_half_of_unit (schauder_unit_of_modulus hm)
end P21481
