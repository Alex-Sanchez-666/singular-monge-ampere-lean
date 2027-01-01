import P21481.DualEffective
import P21481.DiameterOfRatio
import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem full_long_projection {d : ℕ} [NeZero d] [Nontrivial E]
    (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hcomp : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d)
    (hs : AxisSplitting f L p k) (V : Submodule ℝ E)
    (ht : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection)) :
    Tendsto (fun t => diam (sectionAt univ f t)) atTop atTop ∧
    ∀ v : V, ∃ y ∈ dualEffective f, V.orthogonalProjectionOnto y = v := by
  obtain ⟨c,hc,D,_,ν,hν,he,_⟩ := hs
  have hp := fixed_projection_ball f hn hcomp V
    (fun t => longPlane (p t).w k.val) hc ht (he.mono fun _ h => h.2.2)
  have hz : Tendsto (fun t : ℝ => D*t^(-ν)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hν).const_mul D
  have hd := diameter_of_ratio f hcomp L a hf p k
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun t => (div_pos ((p t).pos k) ((p t).pos 0)).le)
      (he.mono fun _ h => h.2.1))
  refine ⟨hd,?_⟩
  intro v
  obtain ⟨t,ht',hb,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hp.and (hd.eventually (eventually_ge_atTop (‖v‖/(c/2)))))).exists
  have hmem : v ∈ closedBall 0 (c/2 * diam (sectionAt univ f t)) := by
    rw [mem_closedBall_zero_iff,mul_comm]
    exact (div_le_iff₀ (half_pos hc)).mp hg
  obtain ⟨y,hy,heq⟩ := hb hmem
  exact ⟨y,⟨t,ht',hy⟩,heq⟩

end P21481
