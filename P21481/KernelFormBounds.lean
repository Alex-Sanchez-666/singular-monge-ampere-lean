import P21481.CoreKernelForm
import P21481.EdgeKernelForm
import P21481.HomogeneousGradient
import P21481.KernelHessian
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem kernel_form_bounds {q : E → ℝ} {b c C : ℝ}
    (ho : IsOpen W) (hw : IsCompact (closure W))
    (hW : ∀ z ∈ W, q z < 1) (hn : ∀ z, 0 ≤ q z) (hz : q 0 = 0)
    (hcont : Continuous q) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (hb : 0 < b) (hc : 0 < c)
    (hbound : ∀ z, z ≠ 0 → ∀ v,
      c*‖v‖^2 ≤ lineSecond q z v ∧ lineSecond q z v ≤ C*‖v‖^2)
    (hsub : ∀ z, q z < 1 → z ∈ W) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ z ∈ W, ∀ v,
      let B := angularForm (b+1) (q z) (lineFirst q z v) (‖v‖^2)
      L*B ≤ lineSecond (coneKernel b q) z v ∧ lineSecond (coneKernel b q) z v ≤ U*B := by
  obtain ⟨t,ht,he⟩ := coneKernel_edge hW hw hb
  let m := max 0 t
  have hm : m < 1 := max_lt zero_lt_one ht
  let K := closure W ∩ {z | q z ≤ m}
  have hK : IsCompact K := hw.inter_right (isClosed_le hcont continuous_const)
  have hi : K ⊆ W := fun z h => hsub z (lt_of_le_of_lt h.2 hm)
  have hne (z : E) (h : 0 < q z) : z ≠ 0 := by intro h'; simp [h',hz] at h
  have hs' := fun z h => hs z (hne z h)
  have hk : ContDiffOn ℝ ∞ (coneKernel b q) W :=
    fun z h => (coneKernel_smooth hcont hb hs' (hW z h)).contDiffWithinAt
  obtain ⟨B,hB,hg⟩ := homogeneous_gradient_bound hs hr hw
  obtain ⟨D,hD,hk'⟩ := compact_hessian_upper ho hk hK hi
  let A := (1-m)^(-(b+1))+(1-m)^(-(b+1)-1)*B
  have hA : 0 < A := by have := sub_pos.mpr hm; unfold A; positivity
  let d := min 2 (b*c)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (d/A) (min (b*c) (b*(b+1))),max D (max (b*C) (b*(b+1))),
    by positivity,by positivity,?_⟩
  intro z h v F
  have hF : 0 ≤ F := angularForm_nonneg _ _ (hW z h) (sq_nonneg _)
  by_cases hq : q z ≤ m
  · obtain ⟨h1,h2⟩ := core_form_bounds (by positivity : 0 < b+1) (hn z) hq hm
      (sq_nonneg _) (hg z h v)
    have h3 := coneKernel_hessian ho hcont hW hb hs' hc
      (fun y _ hy u => (hbound y (hne y hy) u).1) h v
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hF) (le_trans ?_ h3)
      calc
        _ ≤ d/A*(A*‖v‖^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hA.ne']
    · exact (hk' z ⟨subset_closure h,hq⟩ v).trans
        (mul_le_mul (le_max_left _ _) h1 (sq_nonneg _) (by positivity))
  let S := W ∩ {y | m < q y}
  have hS : IsOpen S := ho.inter (isOpen_lt continuous_const hcont)
  have hmem : z ∈ S := ⟨h,lt_of_not_ge hq⟩
  have hn' (y : E) (hy : y ∈ S) := hne y (lt_of_le_of_lt (le_max_left 0 t) hy.2)
  have heq := edge_kernel_hessian hS (hk.mono inter_subset_left)
    (show ContDiffOn ℝ ∞ q S from fun y hy => (hs y (hn' y hy)).contDiffWithinAt)
    (fun y hy => hW y hy.1) (fun y hy => he y hy.1 (lt_of_le_of_lt (le_max_right _ _) hy.2))
    hmem v
  obtain ⟨h1,h2⟩ := hbound z (hn' z hmem) v
  obtain ⟨h3,h4⟩ := edge_kernel_comparison (p:=lineFirst q z v) hb (hW z h) (sq_nonneg _) h1 h2
  rw [heq]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hF).trans h3,
    h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)⟩
end P21481
