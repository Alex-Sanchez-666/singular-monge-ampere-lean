import P21481.SectionBlowup
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

theorem blowup_axes_small (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D)
    (i : ℕ → Fin d) : Tendsto (fun n => (q.p n).l (i n)) atTop (𝓝 0) := by
  let B := closedBall (0:E) q.R
  let K := fun n => sectionAt B u (q.t n)
  have hK : IsCompact (K 0) := sectionAt_isCompact q.radius (q.heights 0).1.le
    (Subset.refl _) ((hc.continuousOn ho).mono hD)
  have hm : Antitone K := fun _ _ h => sectionAt_mono (q.decreasing.antitone h)
  have hzero : sectionAt B u 0 = {0} := by
    rw [sectionAt_zero hu,slopes_restrict hc hD
      (ball_subset_interior_closedBall (mem_ball_self q.radius)),normalized_singleton ho hc hu hn hma]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U := fun n => ball (0:E) (ε/2) ∪ (K n)ᶜ
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_ball.union (sectionAt_isClosed _ _ _).isOpen_compl
  have hcov : K 0 ⊆ ⋃ n, U n := by
    intro y _
    by_contra hy
    have hy' (n : ℕ) : y ∈ K n := by
      by_contra h
      exact hy (mem_iUnion.mpr ⟨n,Or.inr h⟩)
    have he : y ∈ sectionAt B u 0 :=
      fun x hx => ge_of_tendsto q.small (Eventually.of_forall fun n => hy' n x hx)
    rw [hzero,mem_singleton_iff] at he
    subst y
    exact hy (mem_iUnion.mpr ⟨0,Or.inl (mem_ball_self (half_pos hε))⟩)
  have hmon : Monotone U := fun _ _ h => union_subset_union_right _ (compl_subset_compl.mpr (hm h))
  obtain ⟨n,hn⟩ := hK.elim_directed_cover U hU hcov hmon.directed_le
  filter_upwards [eventually_ge_atTop n] with m hnm
  have hb (x : E) (hx : x ∈ K m) : dist x 0 < ε/2 :=
    (hn (hm (Nat.zero_le m) hx)).resolve_right (not_not.mpr (hm hnm hx))
  have hd : diam (K m) ≤ ε := by
    apply diam_le_of_forall_dist_le hε.le
    intro x hx y hy
    linarith [hb x hx,hb y hy,dist_triangle_right x y 0]
  have hle := (q.diamLower m).trans hd
  rw [dist_zero_right,Real.norm_of_nonneg ((q.p m).pos _).le]
  linarith [(q.p m).order (Fin.zero_le (i m))]
end P21481
