import P21481.ConeKernel
import P21481.KernelPowerLower
import P21481.JetOperations
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Set E} {q : E → ℝ} {w : E} {β c : ℝ}

theorem coneKernel_hessian (ho : IsOpen W) (hq : Continuous q)
    (hW : ∀ z ∈ W, q z < 1) (hb : 0 < β)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hc : 0 < c) (h2 : ∀ z ∈ W, 0 < q z → ∀ v, c*‖v‖^2 ≤ lineSecond q z v)
    (hw : w ∈ W) (v : E) :
    min 2 (β*c)*‖v‖^2 ≤ lineSecond (coneKernel β q) w v := by
  have hk : ContDiffOn ℝ ∞ (coneKernel β q) W :=
    fun z hz => (coneKernel_smooth hq hb hs (hW z hz)).contDiffWithinAt
  have hbase := mul_le_mul_of_nonneg_right (min_le_left (2:ℝ) (β*c)) (sq_nonneg ‖v‖)
  rcases le_or_gt (q w) 0 with h|h
  · obtain ⟨S,hi,hS,hwS⟩ := _root_.mem_nhds_iff.mp (coneKernel_core β hq h hb)
    have hjet := affine_jet (kernelBase_jet (W ∩ S)) (smoothPlus 0) 1
    have he : EqOn (coneKernel β q) (fun z => smoothPlus 0 + 1 * kernelBase z) (W ∩ S) := by
      intro z hz
      simp only [one_mul,add_comm (smoothPlus 0)]
      exact hi hz.2
    have hj := (jet_unique (ho.inter hS) (smooth_line_jet (ho.inter hS) (hk.mono inter_subset_left))
      hjet he (w:=w) ⟨hw,hwS⟩ v).2
    rw [hj,one_mul]
    exact hbase
  let S := W ∩ {z | 0 < q z}
  have hS : IsOpen S := ho.inter (isOpen_lt continuous_const hq)
  have hd : ContDiffOn ℝ ∞ q S := fun z hz => (hs z hz.2).contDiffWithinAt
  have hj : LineJet S (fun z => 1-q z) (fun z u => -lineFirst q z u)
      (fun z u => -lineSecond q z u) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using affine_jet (smooth_line_jet hS hd) 1 (-1)
  have hg := power_jet hj (fun z hz => sub_pos.mpr (hW z hz.1)) (-β)
  have he := smoothMax_jet (kernelBase_jet S) hg
  have heq := (jet_unique hS (smooth_line_jet hS (hk.mono inter_subset_left))
    he (fun _ _ => rfl) (w:=w) ⟨hw,h⟩ v).2
  rw [heq]
  apply joinSecond_lower hbase
  have hlow := mul_le_mul_of_nonneg_right (min_le_right (2:ℝ) (β*c)) (sq_nonneg ‖v‖)
  rw [mul_assoc β c] at hlow
  exact hlow.trans (kernel_power_lower hb (sub_pos.mpr (hW w hw)) (by linarith)
    (by positivity) (h2 w hw h v))
end P21481
