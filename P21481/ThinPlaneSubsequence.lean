import P21481.BodyLimit
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

theorem thin_plane_subsequence {K : NonemptyCompacts E} {A : ℕ → NonemptyCompacts E}
    (ha : Tendsto A atTop (𝓝 K)) (V : ℕ → Submodule ℝ E)
    {k : ℕ} (hk : ∀ n, Module.finrank ℝ (V n) = k)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, ∀ x ∈ (A n : Set E), ‖x - (V n).starProjection x‖ ≤ δ n) :
    ∃ (W : Submodule ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧ Module.finrank ℝ W = k ∧
      Submodule.span ℝ (K : Set E) ≤ W ∧
      Tendsto (fun n => (V (φ n)).starProjection) atTop (𝓝 W.starProjection) := by
  have hb (n) : (V n).starProjection ∈ closedBall (0:E →L[ℝ] E) 1 :=
    mem_closedBall_zero_iff.mpr (V n).starProjection_norm_le
  obtain ⟨P,_,φ,hφ,hp⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  let W := LinearMap.range P.toLinearMap
  have he : P = W.starProjection := projection_limit_range (V:=V ∘ φ) hp
  rw [he] at hp
  refine ⟨W,φ,hφ,?_,?_,hp⟩
  · obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hp 1 one_pos).exists
    rw [← hk (φ n)]
    exact le_antisymm (nearby_plane_rank_le _ _ (by rw [dist_comm]; exact hn))
      (nearby_plane_rank_le _ _ hn)
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨p,hp',hl⟩ := body_limit_approx ha hx
  have hl' := hl.comp hφ.tendsto_atTop
  have hc : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hu : Tendsto (fun n => (V (φ n)).starProjection (p (φ n))) atTop (𝓝 (W.starProjection x)) :=
    (hc.tendsto _).comp (hp.prodMk_nhds hl')
  have hz : ‖x - W.starProjection x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' (hl'.sub hu).norm (hd.comp hφ.tendsto_atTop)
      (fun n => ht _ _ (hp' (φ n)))
  exact W.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))).symm

end P21481
