import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_limit_convex (V : Submodule ℝ E) (k : ℕ)
    {f H : E → ℝ} (hc : ConvexOn ℝ univ f)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : ∀ (x : V) (z : Vᗮ), Tendsto (fun n => cylinderScale V f k (t n) x z)
      atTop (𝓝 (H ((x:E)+(z:E))))) :
    ConvexOn ℝ univ H := by
  let A (s : ℝ) : E →L[ℝ] E :=
    s^((k:ℝ)/(k+1)) • V.starProjection + s • Vᗮ.starProjection
  have hl (x : E) : Tendsto (fun n => f (A (t n) x) / t n) atTop (𝓝 (H x)) := by
    have hh := h (V.orthogonalProjectionOnto x) (Vᗮ.orthogonalProjectionOnto x)
    have he : V.starProjection x + Vᗮ.starProjection x = x := by
      rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
    change Tendsto _ _ (𝓝 (H (V.starProjection x + Vᗮ.starProjection x))) at hh
    rw [he] at hh
    exact hh
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (hl _) (((hl x).const_mul a).add ((hl y).const_mul b))
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  change f (A (t n) (a • x + b • y)) / t n ≤
    a * (f (A (t n) x) / t n) + b * (f (A (t n) y) / t n)
  rw [map_add,map_smul,map_smul,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (hc.2 (mem_univ _) (mem_univ _) ha hb he) hn.le

end P21481
