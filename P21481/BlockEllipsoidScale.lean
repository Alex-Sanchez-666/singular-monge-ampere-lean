import P21481.BlockEllipsoid
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem block_ellipsoid_iff (V : Submodule ℝ E) {R L : ℝ} (hl : 0 < L) (x : E) :
    x ∈ blockEllipsoid V R L ↔
    (‖x‖^2 - ‖V.starProjection x‖^2) / L^2 + ‖V.starProjection x‖^2 / R^2 < 1 := by
  change ‖x‖^2 + ((L/R)^2 - 1)*‖V.starProjection x‖^2 < L^2 ↔ _
  rw [div_pow,div_add' _ _ _ (by positivity : L^2 ≠ 0),div_lt_iff₀ (by positivity : 0 < L^2)]
  ring_nf

theorem block_ellipsoid_scale (V : Submodule ℝ E) {R L K t : ℝ}
    (hl : 0 < L) (hk : 0 < K) (ht : 0 < t) (ht' : t ≤ 1) (h : t*L ≤ K) :
    MapsTo (fun x => t • x) (blockEllipsoid V R L) (blockEllipsoid V R K) := by
  intro x hx
  rw [block_ellipsoid_iff V hl] at hx
  rw [block_ellipsoid_iff V hk,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,
    mul_pow,mul_pow,← mul_sub]
  have ha : 0 ≤ ‖x‖^2 - ‖V.starProjection x‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le x) 2)
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hx
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) ha
    rw [mul_pow] at hu
    linarith
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht')) (sq_nonneg _)

end P21481
