import P21481.HomogeneousGradient
import P21481.GaugeGradient
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E}

theorem normal_coefficient_bounds {q : E → ℝ}
    (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ q z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (hq : ∀ z ∈ W, 0 ≤ q z ∧ q z < 1) (hw : IsCompact (closure W)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ W,
      c ≤ 1-q z + ‖gradient q z‖^2 ∧ 1-q z + ‖gradient q z‖^2 ≤ C := by
  obtain ⟨B,hB,hb⟩ := homogeneous_gradient_bound hs hh hw
  obtain ⟨R,hR⟩ := hw.bddAbove_image ((continuous_norm : Continuous (fun x : E => ‖x‖)).pow 2).continuousOn
  refine ⟨1/(2+max 0 R),1+B,by positivity,by positivity,?_⟩
  intro z hz
  obtain ⟨h0,h1⟩ := hq z hz
  have he : ⟪gradient q z,z⟫ = 2*q z := by
    by_cases h : z = 0
    · subst z
      have h2 := hh 0 2 (by norm_num)
      rw [smul_zero] at h2
      rw [inner_zero_right]
      linarith
    have hd := (hasDerivAt_id' (1:ℝ)).smul_const z
    have hf := ((hs z h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (by simp)
    have hg := (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (q z))
    have ht := hf.unique (hg.congr_of_eventuallyEq
      ((eventually_gt_nhds (by norm_num : (0:ℝ) < 1)).mono fun r h => hh z r h))
    rw [inner_gradient_left]
    simpa using ht
  have hu := real_inner_le_norm (gradient q z) z
  rw [he] at hu
  have hr : ‖z‖^2 ≤ max 0 R := (show ‖z‖^2 ≤ R from
    hR (mem_image_of_mem _ (subset_closure hz))).trans (le_max_right _ _)
  have ht := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow ‖gradient q z‖] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*q z-1),sq_nonneg (‖gradient q z‖),
      mul_nonneg (sub_nonneg.mpr h1.le) (le_max_left 0 R)]
  have h := hb z hz (gradient q z)
  rw [lineFirst,← inner_gradient_left,real_inner_self_eq_norm_sq] at h
  by_cases hn : ‖gradient q z‖ = 0
  · rw [hn]; nlinarith
  have hp := (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hn)).mp
    (show ‖gradient q z‖^2 * ‖gradient q z‖^2 ≤ B * ‖gradient q z‖^2 by rwa [← sq])
  linarith
end P21481
