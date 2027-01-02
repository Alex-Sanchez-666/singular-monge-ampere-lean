import P21481.LimitSlopePair
import P21481.MedianCompactImage
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

theorem median_uniform_slopes {ι : Type*} (F : Ultrafilter ι)
    {D : ι → Set E} {v : ι → E → ℝ} {g : ι → E → E} {G : E → E}
    (hc : ConvexOn ℝ univ u) (hg : ∀ x, G x ∈ slopes univ u x)
    (hu : ∀ x y, y ∈ slopes univ u x → y = G x)
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter ι) (𝓝 (u z)))
    (hd : ∀ z, ∀ᶠ i in (F : Filter ι), z ∈ D i)
    (hk : IsCompact K) {M : ℝ}
    (hb : ∀ᶠ i in (F : Filter ι), ∀ z ∈ K, z ∈ D i ∧
      g i z ∈ slopes (D i) (v i) z ∧ ‖g i z‖ ≤ M) :
    TendstoUniformlyOn g G (F : Filter ι) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have bad := (not_eventually.mp h).eventually
  have ex (i : ι) (hi : ¬ ∀ x ∈ K, dist (G x) (g i x) < ε) :
      ∃ x ∈ K, ε ≤ dist (G x) (g i x) := by
    by_contra! h'
    exact hi h'
  choose! X H using ex
  have he := bad.mono fun i hi => H i hi
  obtain ⟨x,hx,hxt⟩ := compact_ultralimit F hk (he.mono fun _ h => h.1)
  have hy := he.and hb
  obtain ⟨y,_,hyt⟩ := compact_ultralimit F (isCompact_closedBall (0:E) M)
    (f:=fun i => g i (X i)) (hy.mono fun i hi => mem_closedBall_zero_iff.mpr (hi.2 _ hi.1.1).2.2)
  have hp : y ∈ slopes univ u x := by
    refine limit_slope_pair ht hd hxt hyt ?_ (M:=M) ?_
    · exact hy.mono fun i hi => ⟨(hi.2 _ hi.1.1).1,(hi.2 _ hi.1.1).2.1⟩
    exact hb.mono fun i hi => ⟨_,(hi x hx).2.1,(hi x hx).2.2⟩
  obtain ⟨z,_,hzt⟩ := compact_ultralimit F (compact_entire_slope_image hk hc)
    (f:=fun i => G (X i)) (he.mono fun i hi => ⟨_,hi.1,hg _⟩)
  have hz : z ∈ slopes univ u x := by
    refine limit_slope_pair (V:=fun _ => univ) (v:=fun _ => u)
      (fun _ => tendsto_const_nhds) (fun _ => Eventually.of_forall fun _ => mem_univ _)
      hxt hzt (Eventually.of_forall fun _ => ⟨mem_univ _,hg _⟩) (M:=‖G x‖) ?_
    exact Eventually.of_forall fun _ => ⟨_,hg x,le_rfl⟩
  have hl := ge_of_tendsto (hzt.dist hyt) (he.mono fun _ hi => hi.2)
  rw [hu x z hz,hu x y hp,dist_self] at hl
  exact hε.not_ge hl
end P21481
