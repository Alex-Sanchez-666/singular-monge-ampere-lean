import P21481.AngularExtension
import P21481.ConeExpansion
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]
  {W U : Set E}

theorem edge_positive_bounds {F B : E → ℝ}
    (ho : IsOpen W) (hw : IsCompact (closure W)) (h0 : 0 ∈ W)
    (hu : IsOpen U) (hf : frontier W ⊆ U)
    (hi : ContinuousOn F W) (hp : ∀ z ∈ W, 0 < F z)
    (hb : ∀ z ∈ frontier W, ContinuousAt B z ∧ 0 < B z)
    (he : ∀ z ∈ W ∩ U, F z = B z) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ W, c ≤ F z ∧ F z ≤ C := by
  classical
  let T := W.piecewise F B
  have ht (z : E) (hz : z ∈ closure W) : ContinuousAt T z ∧ 0 < T z := by
    by_cases h : z ∈ W
    · refine ⟨(hi.continuousAt (ho.mem_nhds h)).congr ?_,by simpa [T,h] using hp z h⟩
      filter_upwards [ho.mem_nhds h] with y hy
      simp [T,hy]
    have hh : z ∈ frontier W := ⟨hz,fun hy => h (interior_subset hy)⟩
    refine ⟨(hb z hh).1.congr ?_,by simpa [T,h] using (hb z hh).2⟩
    filter_upwards [hu.mem_nhds (hf hh)] with y hy
    by_cases h' : y ∈ W
    · simp [T,h',he y ⟨h',hy⟩]
    simp [T,h']
  have hc : ContinuousOn T (closure W) := fun z hz => (ht z hz).1.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := hw.exists_isMinOn ⟨0,subset_closure h0⟩ hc
  obtain ⟨y,hy,hmax⟩ := hw.exists_isMaxOn ⟨0,subset_closure h0⟩ hc
  refine ⟨_,_,(ht x hx).2,(ht y hy).2,?_⟩
  intro z hz
  rw [show F z = T z by simp [T,hz]]
  exact ⟨hmin (subset_closure hz),hmax (subset_closure hz)⟩
end P21481
