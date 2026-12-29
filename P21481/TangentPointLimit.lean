import P21481.TangentBounds
import P21481.SlopeMassLimit
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ} {F : Ultrafilter ℝ} {U : E → ℝ}

theorem tangent_point_limit (hd : 0 < d) (ho : IsOpen D) (h0 : (0:E) ∈ D)
    (hc : ConvexOn ℝ D u) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    {L : ℝ} (hL : 0 < L)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D u x, ‖p‖ ≤ L*‖x‖^(1/(d:ℝ)))
    (hF : (F : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ V : E → ℝ, ∀ z, Tendsto (fun r => tangentScale d r u z) (F : Filter ℝ) (𝓝 (V z)) := by
  have H (z : E) : ∃ y : ℝ, Tendsto (fun r => tangentScale d r u z) (F : Filter ℝ) (𝓝 y) := by
    obtain ⟨M,_,hM⟩ := tangent_local_bounds hd ho h0 hc hL hs (isCompact_singleton (x:=z))
    have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, tangentScale d r u z ∈ Icc 0 (M*‖z‖) := by
      filter_upwards [hM,self_mem_nhdsWithin] with r hr hr'
      have hr0 : 0 < r := hr'
      obtain ⟨hz,⟨p,hp⟩,hbp⟩ := hr z (mem_singleton _)
      refine ⟨div_nonneg (hn _ hz) (by positivity : 0 ≤ r^d*r),?_⟩
      have hi := hp 0 (show (r^d) • (0:E) ∈ D by simpa using h0)
      have he : tangentScale d r u 0 = 0 := by simp [tangentScale,hu]
      rw [he,zero_sub,inner_neg_right] at hi
      exact (show tangentScale d r u z ≤ ⟪p,z⟫ by linarith).trans
        ((real_inner_le_norm p z).trans (mul_le_mul_of_nonneg_right (hbp p hp) (norm_nonneg _)))
    obtain ⟨y,_,ht⟩ := compact_ultralimit F isCompact_Icc (hb.filter_mono hF)
    exact ⟨y,ht⟩
  choose V hV using H
  exact ⟨V,hV⟩
end P21481
