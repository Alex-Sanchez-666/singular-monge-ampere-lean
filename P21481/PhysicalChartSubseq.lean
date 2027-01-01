import P21481.PhysicalChart
import P21481.TailDiagonal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem physical_chart_exists {f : E → ℝ} {t : ℝ} (ht : 0 < t)
    (hn : ∀ z, 0 ≤ f z) (hd : ∀ r > 0, 0 < diam (sectionAt univ f r)) :
    ∃ C, PhysicalChart f t C := by
  obtain ⟨g,hg,hb,he⟩ := chart_normalized_potential ht hn hd
  have hc : Continuous (heightBody g hg hb) :=
    (height_bodies_equicontinuous (fun _ => g) zero_le_one (fun _ => hg) (fun _ => hb)).continuous 0
  exact ⟨⟨_,hc⟩,ht,hn,hd,fun v => he v.val⟩

theorem physical_chart_subseq {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)}
    (h : ∀ i, ∃ f t, PhysicalChart f t (A i)) :
    ∃ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 B) := by
  let _ : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  have he (i : ℕ) : ∃ g : E → ℝ, ∃ (hg : ∀ z, 0 ≤ g z)
      (hb : sectionAt univ g 1 ⊆ closedBall (0:E) 1),
      heightBody g hg hb = ⇑(A i) := by
    obtain ⟨f,t,ht,hn,hd,hA⟩ := h i
    obtain ⟨g,hg,hb,hg'⟩ := chart_normalized_potential ht hn hd
    refine ⟨g,hg,hb,?_⟩
    funext v
    exact NonemptyCompacts.ext ((hg' v.val).trans (hA v).symm)
  choose g hg hb heq using he
  obtain ⟨B,φ,hφ,hB⟩ := height_bodies_subseq g zero_le_one hg hb
  refine ⟨B,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr ?_⟩
  simp_rw [heq] at hB
  exact hB

end P21481
