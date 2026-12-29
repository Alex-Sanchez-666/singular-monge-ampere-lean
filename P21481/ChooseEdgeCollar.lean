import P21481.CompactAmplitude
import P21481.ThinCollar
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem choose_edge_collar {U : Set E} {δ : E → ℝ} {β c a : ℝ}
    {A : E × ℝ → ℝ} (ho : IsOpen W) (hw : IsCompact (closure W))
    (hu : IsOpen U) (hf : frontier W ⊆ U)
    (hd : Continuous δ) (hz : ∀ w ∈ frontier W, δ w = 0)
    (hb : 0 < β) (hc : 0 < c) (ha : 0 < a) (ha' : a < 1)
    (hA : ∀ w ∈ closure W ∩ U, ContDiffAt ℝ ∞ A (w,δ w^β) ∧ 0 < A (w,δ w^β)) :
    ∃ (K : Set E) (M ε : ℝ), IsCompact K ∧ K ⊆ W ∧ W \ K ⊆ U ∧
      0 < M ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ w ∈ W \ K, δ w ≤ c*ε^2 ∧ δ w^β ≤ ε) ∧
      ∀ w ∈ W \ K, let x := (w,δ w^β)
        0 ≤ A x ∧ 4*M*ε ≤ A x*a*(1-a) ∧ amplitudeBounds A x M := by
  obtain ⟨T,ht,hf',ht'⟩ := normal_exists_closure_subset isClosed_frontier hu hf
  let D := fun w => (w,δ w^β)
  have hD : Continuous D := continuous_id.prodMk (hd.rpow_const fun _ => Or.inr hb.le)
  have hS := (hw.inter_right (isClosed_closure (s:=T))).image hD
  have hpt : ∀ x ∈ D '' (closure W ∩ closure T), ContDiffAt ℝ ∞ A x ∧ 0 < A x := by
    rintro _ ⟨w,h,rfl⟩
    exact hA w ⟨h.1,ht' h.2⟩
  obtain ⟨M,ε,hM,he,he',hB⟩ := compact_amplitude_bounds hS (fun x h => (hpt x h).1)
    (fun x h => (hpt x h).2) ha ha'
  obtain ⟨K,hK,hi,hs,hsmall⟩ := thin_collar ho hw ht hf' hd hz hb hc he
  refine ⟨K,M,ε,hK,hi,fun _ h => ht' (subset_closure (hs h)),hM,he,he',hsmall,?_⟩
  intro w h
  exact hB (D w) (mem_image_of_mem _ ⟨subset_closure h.1,subset_closure (hs h)⟩)
end P21481
