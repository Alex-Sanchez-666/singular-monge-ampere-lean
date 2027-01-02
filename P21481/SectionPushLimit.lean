import P21481.SectionCompactness
import P21481.SectionLimitCompact
import P21481.DirMaximizer
import P21481.LocalAlexandrovLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_push_mass (hk : IsCompact K) (hne : K.Nonempty) (hc : ContinuousOn u K)
    {M : ℝ} (hb : slopeImage K u A ⊆ closedBall 0 M)
    (hs : A ⊆ K) (ha : MeasurableSet A) :
    ((μ.restrict (closedBall (0:E) M)).map (gradient (openConjugate K u))) A =
      μ (slopeImage K u A) := by
  have ht : Measurable (gradient (openConjugate K u)) := gradient_measurable _
  rw [Measure.map_apply ht ha,Measure.restrict_apply (ht ha)]
  apply measure_congr
  filter_upwards [compact_inverse_ae μ hk hne hc] with y hy
  apply propext
  constructor
  · rintro ⟨h,_⟩
    exact ⟨_,h,hy.2.1⟩
  rintro ⟨x,hx,hp⟩
  exact ⟨show gradient (openConjugate K u) y ∈ A by rwa [hy.2.2 x (hs hx) hp],hb ⟨x,hx,hp⟩⟩

theorem section_push_limit (hk : IsCompact K) (hne : K.Nonempty)
    (hl : IsCompact A) (hs : A ⊆ interior K)
    {v : ℕ → E → ℝ} (hv : ∀ i, ContinuousOn (v i) K)
    (hc : ContinuousOn u K) (ht : TendstoUniformlyOn v u atTop K) :
    ∃ (σ : ℕ → Measure E) (ρ : Measure E), CompactTestLimit σ ρ ∧ IsFiniteMeasure ρ ∧
      (∀ B ⊆ A, MeasurableSet B → ρ B = μ (slopeImage K u B)) ∧
      ∀ᶠ i in atTop, ∀ B ⊆ A, MeasurableSet B → σ i B = μ (slopeImage K (v i) B) := by
  obtain ⟨C,hC,hb⟩ := (hk.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  obtain ⟨M,hm⟩ := dir_local_bound hl hs (by positivity : 0 ≤ C+1)
  have aux (f : E → ℝ) (hf : ContinuousOn f K) (h : ∀ x ∈ K, dist (u x) (f x) < 1)
      (B : Set E) (hB : B ⊆ A) (hB' : MeasurableSet B) :
      ((μ.restrict (closedBall (0:E) M)).map (gradient (openConjugate K f))) B =
        μ (slopeImage K f B) := by
    apply section_push_mass μ hk hne hf _ (hB.trans (hs.trans interior_subset)) hB'
    rintro p ⟨x,hx,hp⟩
    apply mem_closedBall_zero_iff.mpr (hm f _ x (hB hx) p hp)
    intro y hy
    rw [← Real.norm_eq_abs]
    have hh := h y hy
    rw [dist_comm,dist_eq_norm] at hh
    linarith [norm_le_norm_sub_add (f y) (u y),hb (u y) (mem_image_of_mem u hy)]
  have : IsFiniteMeasure (μ.restrict (closedBall (0:E) M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine ⟨_,_,compact_push_limit μ hk hne hv hc ht (isCompact_closedBall (0:E) M),
    by infer_instance,aux u hc (by simp),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with i hi
  exact aux _ (hv i) hi
end P21481
