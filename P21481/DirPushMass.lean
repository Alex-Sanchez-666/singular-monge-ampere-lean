import P21481.DirCompactTests
import P21481.DirMaximizer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dir_push_mass (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) {A : Set E} (hm : MeasurableSet A) :
    (μ.map (gradient (openConjugate K u))) A =
      μ (slopeImage K u (A ∩ K)) := by
  rw [Measure.map_apply (gradient_measurable _) hm]
  apply measure_congr
  filter_upwards [compact_inverse_ae μ hk hne hu] with y hy
  apply propext
  constructor
  · intro h
    exact ⟨_,⟨h,hy.1⟩,hy.2.1⟩
  rintro ⟨x,hx,hp⟩
  exact (show gradient (openConjugate K u) y ∈ A by rw [hy.2.2 x hx.2 hp]; exact hx.1)

theorem dir_push_finite (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K) :
    (μ.map (gradient (openConjugate K u))) A ≠ ∞ := by
  obtain ⟨M,hM,hm⟩ := (hk.image_of_continuousOn hu).isBounded.exists_pos_norm_le
  obtain ⟨R,hr⟩ := dir_local_bound ha hs hM.le
  rw [dir_push_mass μ hk hne hu ha.measurableSet]
  apply measure_ne_top_of_subset _ (isCompact_closedBall (0:E) R).measure_lt_top.ne
  rintro y ⟨x,hx,hp⟩
  exact mem_closedBall_zero_iff.mpr (hr u (fun z hz => hm _ (mem_image_of_mem _ hz)) x hx.1 y hp)

theorem dir_measure_tests {S : Set E} (ho : IsOpen S) (hs : S ⊆ K) (hk : IsCompact K)
    (σ ν : Measure E) [IsFiniteMeasure ν]
    (hfin : ∀ A ⊆ S, IsCompact A → σ A ≠ ∞)
    (he : ∀ g : E → ℝ, Continuous g → ∀ A : Set E, IsCompact A →
      A ⊆ S → (∀ x ∉ A, g x = 0) → (∫ x, g x ∂σ) = ∫ x, g x ∂ν) :
    σ.restrict S = ν.restrict S := by
  obtain ⟨F,hF,hU⟩ := dir_compact_cover ho hs hk
  rw [← hU,Measure.restrict_iUnion_congr]
  intro n
  have hn : F n ⊆ S := hU ▸ subset_iUnion F n
  obtain ⟨L,hl,_,hnl,hls⟩ := exists_compact_closed_between (hF n) ho hn
  have : IsFiniteMeasure (σ.restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hfin L hls hl)⟩
  have h : (σ.restrict L).restrict (interior L) = ν.restrict (interior L) := by
    apply dir_finite_tests isOpen_interior
    intro g hg _ _ hz
    have h0 : ∀ x ∉ L, g x = 0 := fun x hx => hz x (fun h => hx (interior_subset h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    exact he g hg L hl hls h0
  rw [Measure.restrict_restrict_of_subset interior_subset] at h
  exact Measure.restrict_congr_mono hnl h
end P21481
