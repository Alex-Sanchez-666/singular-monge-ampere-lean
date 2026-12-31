import P21481.TubeParallelSlopes
import P21481.RangeTopology
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

variable {m y z : E} {r s a : ℝ}

theorem flat_projection_bound (K : Submodule ℝ E) (ha : 0 < a)
    (hz : ∀ w : K, ‖w‖ ≤ a → z + (w:E) ∈ outerNormals X m)
    (hy : y ∈ X) {x : E} (hx : ‖x-z‖ ≤ s) (hm : 0 ≤ ⟪x,y-m⟫) :
    a * ‖K.orthogonalProjectionOnto (y-m)‖ ≤ s * ‖y-m‖ := by
  have hs := (norm_nonneg _).trans hx
  let p := K.orthogonalProjectionOnto (y-m)
  change a * ‖p‖ ≤ _
  by_cases hp : p = 0
  · rw [hp,norm_zero,mul_zero]
    positivity
  have hpn := (norm_pos_iff.mpr hp).ne'
  let w : K := (a/‖p‖) • p
  have hw : ‖w‖ ≤ a := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a/‖p‖),div_mul_cancel₀ _ hpn]
  have hi : ⟪y-m,(w:E)⟫ = a*‖p‖ := by
    change ⟪y-m,(a/‖p‖) • (p:E)⟫ = _
    rw [real_inner_smul_right,← K.inner_orthogonalProjectionOnto_eq_of_mem_right p (y-m)]
    change (a/‖p‖) * ⟪p,p⟫ = _
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hn := hz w hw y hy
  rw [inner_add_left,real_inner_comm (y-m) (w:E),hi] at hn
  have hc := (real_inner_le_norm (x-z) (y-m)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [inner_sub_left] at hc
  linarith
end P21481
