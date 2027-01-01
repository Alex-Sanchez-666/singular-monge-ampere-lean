import P21481.OrderedProjectionPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem ordered_local_plane (V W : Submodule ℝ E) (hw : W ≠ ⊤) (hn : W ≠ ⊥)
    {f : E → ℝ} (ho : OrderedBlocks V f) {b t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hl : ∀ x : E, ‖x‖ ≤ 1/2 → Tendsto (fun n => f (b n • x) / t n)
      atTop (𝓝 (c * ‖W.starProjection x‖^p))) : W = V := by
  have cmp (x y : E) (h : ∀ r : ℝ, f (r • x) ≤ f (r • y)) :
      ‖W.starProjection x‖^p ≤ ‖W.starProjection y‖^p := by
    let s := (1/2:ℝ)/(‖x‖+‖y‖+1)
    have hs : 0 < s := by unfold s; positivity
    have bound (z : E) (hz : ‖z‖ ≤ ‖x‖+‖y‖+1) : ‖s • z‖ ≤ 1/2 := by
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      exact (mul_le_mul_of_nonneg_left hz hs.le).trans_eq (div_mul_cancel₀ _ (by positivity))
    have hle := le_of_tendsto_of_tendsto
      (hl _ (bound x (by linarith [norm_nonneg y])))
      (hl _ (bound y (by linarith [norm_nonneg x]))) (Eventually.of_forall (fun i => by
        simp only [smul_smul]
        exact div_le_div_of_nonneg_right (h _) (ht i).le))
    simp only [map_smul,norm_smul,Real.norm_of_nonneg hs.le,
      Real.mul_rpow hs.le (norm_nonneg _)] at hle
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hle hc) (Real.rpow_pos_of_pos hs p)
  apply ordered_projection_plane V W hw hn hp
  constructor
  · intro x hx z hz y hy w hw' he he'
    have eq (r : ℝ) : f (r • (x+z)) = f (r • (y+w)) := by
      rw [smul_add,smul_add]
      exact ho.radial _ (V.smul_mem r hx) _ (Vᗮ.smul_mem r hz) _ (V.smul_mem r hy)
        _ (Vᗮ.smul_mem r hw') (by simp [norm_smul,he]) (by simp [norm_smul,he'])
    exact le_antisymm (cmp _ _ (fun r => (eq r).le)) (cmp _ _ (fun r => (eq r).ge))
  intro x hx z hz he
  exact cmp z x (fun r => ho.order _ (V.smul_mem r hx) _ (Vᗮ.smul_mem r hz)
    (by simp [norm_smul,he]))

end P21481
