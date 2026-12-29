import P21481.EdgeJet
import P21481.EdgeCurvature
import P21481.JetOperations
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem kernel_collar_power {g : E → ℝ} {β : ℝ}
    (ho : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W)
    (hp : ∀ z ∈ W, g z < 1) (hq : ∀ z ∈ W, ∀ v, 0 ≤ lineSecond g z v)
    (he : ∀ z ∈ W, f z = (1-g z)^(-β)) (hb : 0 ≤ β) (hs : β*γ ≤ 1)
    {w : E} (hw : w ∈ W) :
    0 < f w ∧ ∀ v, (1+γ)*(lineFirst f w v)^2 ≤ f w*lineSecond f w v := by
  have hd : LineJet W (fun z => 1-g z) (fun z v => -lineFirst g z v)
      (fun z v => -lineSecond g z v) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using affine_jet (smooth_line_jet ho hg) 1 (-1)
  have hu : ∀ z ∈ W, 0 < 1-g z := fun z hz => sub_pos.mpr (hp z hz)
  refine ⟨by rw [he w hw]; exact Real.rpow_pos_of_pos (hu w hw) _,?_⟩
  intro v
  obtain ⟨h1,h2⟩ := jet_unique ho (smooth_line_jet ho hf)
    (power_jet hd hu (-β)) (fun z hz => he z hz) hw v
  rw [h1,h2,he w hw]
  exact edge_power_bound (hu w hw) (neg_nonpos.mpr (hq w hw v)) hb hs
end P21481
