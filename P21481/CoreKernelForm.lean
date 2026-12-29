import P21481.AngularForm
import P21481.LineJet
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem core_form_bounds {b Q m N B p : ℝ} (hb : 0 < b) (hq : 0 ≤ Q)
    (hQ : Q ≤ m) (hm : m < 1) (hN : 0 ≤ N) (hp : p^2 ≤ B*N) :
    N ≤ angularForm b Q p N ∧
    angularForm b Q p N ≤ ((1-m)^(-b)+(1-m)^(-b-1)*B)*N := by
  have h1 := sub_pos.mpr (hQ.trans_lt hm)
  have h2 := sub_pos.mpr hm
  have h3 := sub_le_sub_left hQ 1
  unfold angularForm
  constructor
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hN
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1 (by linarith) (by linarith))) (by positivity)
  rw [add_mul,mul_assoc _ B]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos h2 h3 (by linarith)) hN)
    (mul_le_mul (Real.rpow_le_rpow_of_nonpos h2 h3 (by linarith)) hp (sq_nonneg _) (by positivity))

theorem compact_hessian_upper {k : E → ℝ} {K : Set E} (ho : IsOpen W)
    (hk : ContDiffOn ℝ ∞ k W) (hK : IsCompact K) (hi : K ⊆ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K, ∀ v, lineSecond k x v ≤ D*‖v‖^2 := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
  have hd' := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hd).2
  obtain ⟨D,hD⟩ := hK.bddAbove_image (hd'.continuousOn.norm.mono hi)
  refine ⟨max 1 D,by positivity,?_⟩
  intro z hz v
  let L := fderiv ℝ (fderiv ℝ k) z
  have h : ‖L‖ ≤ max 1 D := (hD (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  calc
    _ ≤ ‖L v v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖L v‖*‖v‖ := (L v).le_opNorm v
    _ ≤ _ := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((L.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
end P21481
