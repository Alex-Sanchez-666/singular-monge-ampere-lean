import P21481.KernelBase
import P21481.SmoothMaxJet
import P21481.KernelThreshold
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Set E} {q : E → ℝ} {w : E} {β c : ℝ}

noncomputable def coneKernel (β : ℝ) (q : E → ℝ) :=
  smoothMax kernelBase (fun z => (1-q z)^(-β))

omit [InnerProductSpace ℝ E] in
theorem coneKernel_positive (β : ℝ) (q : E → ℝ) (z : E) : 0 < coneKernel β q z := by
  exact add_pos_of_pos_of_nonneg (show 0 < kernelBase z by unfold kernelBase; positivity)
    (smoothPlus_nonneg _)

theorem coneKernel_core (β : ℝ) (hq : Continuous q) (hw : q w ≤ 0) (hb : 0 < β) :
    ∀ᶠ z in 𝓝 w, coneKernel β q z = kernelBase z + smoothPlus 0 := by
  have h1 : 1 ≤ 1-q w := by linarith
  have h2 : (1-q w)^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have h3 : (1-q w)^(-β) < kernelBase w := by
    unfold kernelBase
    linarith [sq_nonneg ‖w‖]
  have ht : ContinuousAt (fun z => (1-q z)^(-β)) w :=
    (continuousAt_const.sub hq.continuousAt).rpow_const (.inl (by change 1-q w ≠ 0; linarith))
  filter_upwards [ht.eventually_lt kernelBase_smooth.continuous.continuousAt h3] with z hz
  exact congrArg (kernelBase z + ·) (smoothPlus_left (sub_nonpos.mpr hz.le))

theorem coneKernel_smooth (hq : Continuous q) (hb : 0 < β)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z) (hw : q w < 1) :
    ContDiffAt ℝ ∞ (coneKernel β q) w := by
  rcases le_or_gt (q w) 0 with h|h
  · exact (kernelBase_smooth.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq
      (coneKernel_core β hq h hb)
  have hg : ContDiffAt ℝ ∞ (fun z => (1-q z)^(-β)) w :=
    (contDiffAt_const.sub (hs w h)).rpow_const_of_ne (sub_pos.mpr hw).ne'
  exact kernelBase_smooth.contDiffAt.add
    (smoothPlus_smooth.contDiffAt.comp w (hg.sub kernelBase_smooth.contDiffAt))

theorem coneKernel_edge (hq : ∀ z ∈ W, q z < 1) (hw : IsCompact (closure W)) (hb : 0 < β) :
    ∃ m : ℝ, m < 1 ∧ ∀ z ∈ W, m < q z → coneKernel β q z = (1-q z)^(-β) := by
  obtain ⟨B,hB⟩ := hw.bddAbove_image (kernelBase_smooth (E:=E)).continuous.continuousOn
  obtain ⟨m,hm,h⟩ := kernel_threshold hb (B+1)
  refine ⟨m,hm,?_⟩
  intro z hz hqz
  have h1 : kernelBase z ≤ B := hB (mem_image_of_mem _ (subset_closure hz))
  have h2 : 1 ≤ (1-q z)^(-β) - kernelBase z := by linarith [h _ hqz (hq z hz)]
  unfold coneKernel smoothMax
  rw [smoothPlus_right h2]
  ring
end P21481
