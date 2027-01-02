import P21481.LimitSlopePair
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

theorem contrast_graph {ι : Type*} (F : Ultrafilter ι)
    {D : ι → Set E} {v : ι → E → ℝ} {g : ι → E → E} {H C : ℝ}
    (hu : ∀ x ∈ K, ∀ y ∈ slopes univ u x, ‖H • y - x‖ ≤ C)
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter ι) (𝓝 (u z)))
    (hd : ∀ z, ∀ᶠ i in (F : Filter ι), z ∈ D i)
    (hk : IsCompact K) {M : ℝ}
    (hb : ∀ᶠ i in (F : Filter ι), ∀ z ∈ K, z ∈ D i ∧
      g i z ∈ slopes (D i) (v i) z ∧ ‖g i z‖ ≤ M)
    {ε : ℝ} (hε : C < ε) :
    ∀ᶠ i in (F : Filter ι), ∀ x ∈ K, ‖H • g i x - x‖ < ε := by
  by_contra h
  have bad := (not_eventually.mp h).eventually
  have ex (i : ι) (hi : ¬ ∀ x ∈ K, ‖H • g i x - x‖ < ε) :
      ∃ x ∈ K, ε ≤ ‖H • g i x - x‖ := by
    by_contra! h'
    exact hi h'
  choose! X B using ex
  have he := bad.mono fun i hi => B i hi
  obtain ⟨x,hx,hxt⟩ := compact_ultralimit F hk (he.mono fun _ h => h.1)
  have hy := he.and hb
  obtain ⟨y,_,hyt⟩ := compact_ultralimit F (isCompact_closedBall (0:E) M)
    (f:=fun i => g i (X i)) (hy.mono fun i hi => mem_closedBall_zero_iff.mpr (hi.2 _ hi.1.1).2.2)
  have hp : y ∈ slopes univ u x := by
    refine limit_slope_pair ht hd hxt hyt ?_ (M:=M) ?_
    · exact hy.mono fun i hi => ⟨(hi.2 _ hi.1.1).1,(hi.2 _ hi.1.1).2.1⟩
    exact hb.mono fun i hi => ⟨_,(hi x hx).2.1,(hi x hx).2.2⟩
  have hl := ge_of_tendsto ((hyt.const_smul H).sub hxt).norm (he.mono fun _ hi => hi.2)
  exact hε.not_ge (hl.trans (hu x hx y hp))
end P21481
