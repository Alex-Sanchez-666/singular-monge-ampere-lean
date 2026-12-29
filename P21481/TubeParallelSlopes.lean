import P21481.ParallelOscillation
import P21481.Contact
import P21481.Support
open Filter Metric Set Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {θ : E}

theorem tube_parallel_slopes (K : Submodule ℝ E) (hc : ConvexOn ℝ univ u)
    (hn : ∀ z, 0 ≤ u z) {a : ℝ} (ha : 0 < a)
    (hz : ∀ v : K, ‖v‖ ≤ 2*a → ∀ t : ℝ, 0 ≤ t → u (t • (θ + (v:E))) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ closedBall (0:E) 1, ∀ v : K, ‖v‖ ≤ a →
      ∀ y ∈ slopes univ u (z+(2*R) • θ+R • (v:E)), ‖K.orthogonalProjectionOnto y‖ ≤ ε/R := by
  filter_upwards [parallel_tube_oscillation K hc hn ha hz (mul_pos ha hε),
    eventually_gt_atTop (0:ℝ)] with R hR hr
  intro z hZ v hv y hy
  let p := K.orthogonalProjectionOnto y
  change ‖p‖ ≤ ε/R
  by_cases hp : p = 0
  · rw [hp,norm_zero]
    positivity
  have hpn := (norm_pos_iff.mpr hp).ne'
  let w : K := (a/‖p‖) • p
  have hw : ‖w‖ ≤ a := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a/‖p‖),div_mul_cancel₀ _ hpn]
  have hi : ⟪y,(w:E)⟫ = a*‖p‖ := by
    change ⟪y,(a/‖p‖) • (p:E)⟫ = _
    rw [real_inner_smul_right,← K.inner_orthogonalProjectionOnto_eq_of_mem_right p y]
    change (a/‖p‖) * ⟪p,p⟫ = _
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have ht := hy (z+(2*R) • θ+R • (v:E)+R • (w:E)) trivial
  rw [add_sub_cancel_left,real_inner_smul_right,hi] at ht
  apply (le_div_iff₀ hr).mpr
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith [hR z hZ v hv w hw]
end P21481
