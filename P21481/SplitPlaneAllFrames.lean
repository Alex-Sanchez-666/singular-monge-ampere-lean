import P21481.NormalizedSectionThin
import P21481.AxisSplitting
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E]

theorem split_plane_all_frames {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting f L p k)
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection))
    (M : ℝ → E ≃ₗ[ℝ] E) (b : ℝ → E) (hg : SectionFrames f M b)
    (r : ∀ t, PrincipalFrame (M t) d) :
    Tendsto (fun t => (longPlane (r t).w k.val).starProjection) atTop (𝓝 V.starProjection) := by
  obtain ⟨c,hc',D,_,ν,hν,he,_⟩ := hs
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hb : 0 < B := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  let C := 2*1*B^2/c
  have hC : 0 < C := by unfold C; positivity
  have hz : Tendsto (fun t : ℝ => C*(D*t^(-ν))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hν).const_mul D).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,he,Metric.tendsto_nhds.mp hv (ε/2) (by positivity),
    hz.eventually (gt_mem_nhds (half_pos hε))] with t ht h h1 h2
  have hk := sectionAt_isCompact (u:=f) one_pos ht.le (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hh := axis_le_diameter (p t) hk.isBounded (hf t ht).1
  have hrot := section_plane_rotation (p t) (r t) k hn (le_refl 1) hb hc'
    (show t ∈ Icc t (1*t) by simp) (hf t ht).1 (hf t ht).2 (hg t ht).1 (hg t ht).2
    (fun i hi => (mul_le_mul_of_nonneg_left hh hc'.le).trans (h.1 i hi))
  have hlt := hrot.trans_lt ((mul_le_mul_of_nonneg_left h.2.1 hC.le).trans_lt h2)
  rw [dist_comm] at hlt
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hlt h1).trans_le (add_halves ε).le)

end P21481
