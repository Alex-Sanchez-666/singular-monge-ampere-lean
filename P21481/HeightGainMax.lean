import P21481.HeightGain
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

theorem le_heightGain {v : ℝ} (hy : y ∈ sectionAt univ u v) (x : E) :
    ⟪y,x⟫ - v ≤ heightGain u x v := by
  refine le_csSup ⟨u x,?_⟩ ⟨y,hy,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  change ⟪z,x⟫ - v ≤ u x
  linarith [hz x (mem_univ x)]

theorem heightGain_max (hn : ∀ z, 0 ≤ u z) (h0 : u 0 = 0) (hy : y ∈ slopes univ u x) :
    let a := ⟪y,x⟫ - u x
    0 ≤ a ∧ ∀ v, 0 ≤ v → heightGain u x v ≤ heightGain u x a := by
  have ha : y ∈ sectionAt univ u (⟪y,x⟫ - u x) := by
    intro z hz
    have h := hy z hz
    rw [inner_sub_right] at h
    linarith
  constructor
  · simpa only [inner_zero_right,h0,sub_zero] using ha 0 (mem_univ _)
  intro v hv
  apply le_trans _ (le_heightGain ha x)
  have h : (sectionAt univ u v).Nonempty :=
    ⟨0,fun z _ => by rw [inner_zero_left]; linarith [hn z]⟩
  apply csSup_le (h.image _)
  rintro _ ⟨z,hz,rfl⟩
  change ⟪z,x⟫ - v ≤ _
  linarith [hz x (mem_univ _)]

end P21481
