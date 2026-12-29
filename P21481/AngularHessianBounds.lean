import P21481.KernelFormBounds
import P21481.TransferHessian
import P21481.GaugeBounds
import P21481.SectionGeometry
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem angular_hessian_bounds {b : ℝ} (a : ℕ) (hb : 0 < b)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ E = 1 ∨ PositiveBoundaryCurvature W) :
    let q := gaugeSq W
    let V := angularIntegral a (coneKernel b q)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ W, ∀ v,
      let δ := 1-q z
      let H := δ^(-b)*(‖v‖^2 + δ⁻¹*(lineFirst q z v)^2)
      c*H ≤ lineSecond V z v ∧ lineSecond V z v ≤ C*H := by
  intro q V
  obtain ⟨hs,c,C,hc',_,hh⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hW := gaugeSq_sublevel ho hc h0
  have hq : ∀ z ∈ W, q z < 1 := fun z hz => (hW z).mp hz
  have hn : ∀ z, 0 ≤ q z := fun z => sq_nonneg _
  have hz : q 0 = 0 := by simp [q,gaugeSq]
  have ht : Continuous q := (continuous_gauge hc (ho.mem_nhds h0)).pow 2
  obtain ⟨L,U,hL,hU,H⟩ := kernel_form_bounds ho hw hq hn hz ht hs (gaugeSq_scale W)
    hb hc' hh (fun z h => (hW z).mpr h)
  have hs' : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z := by
    intro z h
    exact hs z (by intro he; rw [he,hz] at h; exact lt_irrefl _ h)
  have hk : ContDiffOn ℝ ∞ (coneKernel b q) W :=
    fun z h => (coneKernel_smooth ht hb hs' (hq z h)).contDiffWithinAt
  let n := a-1+1+1
  refine ⟨L/((n:ℝ)+5+2*b),U/min 1 b,by positivity,by positivity,?_⟩
  intro z h v δ F
  have heq : F = angularForm b (q z) (lineFirst q z v) (‖v‖^2) :=
    (angularForm_factor (hq z h)).symm
  rw [heq]
  exact transfer_hessian_bounds a ho hc h0 hk hs (gaugeSq_scale W) hb hL hU H h (hn z) (hq z h) v
end P21481
