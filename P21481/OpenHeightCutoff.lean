import P21481.Normalize
import P21481.SlopeHeightCutoff
import P21481.HeightGainContinuous
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

theorem open_height_cutoff [FiniteDimensional ℝ E] (hn : ∀ z, 0 ≤ u z)
    (h0 : u 0 = 0) {R : ℝ} (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R)
    {v w : ℝ} (hv : 0 ≤ v) (hw : v < w) :
    let A := {x | heightGain u x v < heightGain u x w}
    let B := {x | heightGain u x w < heightGain u x v}
    IsOpen A ∧ IsOpen B ∧
    (∀ S ⊆ A, slopeImage univ u S ∩ sectionAt univ u v = ∅) ∧
    (∀ S ⊆ B, slopeImage univ u S ∩ sectionAt univ u w = slopeImage univ u S) := by
  have h₁ := heightGain_continuous hn hb hv
  have h₂ := heightGain_continuous hn hb (hv.trans hw.le)
  refine ⟨isOpen_lt h₁ h₂,isOpen_lt h₂ h₁,?_,?_⟩
  · intro S hS
    apply eq_empty_of_forall_notMem
    rintro y ⟨⟨x,hx,hy⟩,h⟩
    exact (slope_height_cutoff hn h0 hb hy hv hw).1 (hS hx) h
  intro S hS
  apply inter_eq_self_of_subset_left
  rintro y ⟨x,hx,hy⟩
  exact (slope_height_cutoff hn h0 hb hy hv hw).2 (hS hx)

end P21481
