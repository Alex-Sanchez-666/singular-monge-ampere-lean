import P21481.CompactPushLimit
import P21481.SharedSlopeBound
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- The truncated pushforward measures the full slope image on a smaller ball. -/
theorem local_push_mass {D : Set E} {r R M : ℝ} (hr : 0 < r) (hlt : r < R)
    (hD : closedBall (0:E) R ⊆ D) (ho : IsOpen D) (hc : ConvexOn ℝ D f)
    (hb : slopeImage D f (ball (0:E) r) ⊆ closedBall 0 M)
    {A : Set E} (ha : MeasurableSet A) (hs : A ⊆ ball (0:E) r) :
    ((μ.restrict (closedBall (0:E) M)).map
      (gradient (openConjugate (closedBall (0:E) R) f))) A = μ (slopeImage D f A) := by
  let K := closedBall (0:E) R
  let T := gradient (openConjugate K f)
  have ht : Measurable T := gradient_measurable _
  rw [Measure.map_apply ht ha,Measure.restrict_apply (ht ha)]
  apply measure_congr
  filter_upwards [compact_inverse_ae μ (isCompact_closedBall (0:E) R)
    ⟨0,mem_closedBall_self (hr.trans hlt).le⟩ ((hc.continuousOn ho).mono hD)] with y hy
  apply propext
  constructor
  · rintro ⟨h,_⟩
    change T y ∈ A at h
    refine ⟨T y,h,?_⟩
    rw [← slopes_restrict hc hD (ball_subset_interior_closedBall (ball_subset_ball hlt.le (hs h)))]
    exact hy.2.1
  rintro ⟨x,hx,hp⟩
  have htx : T y = x := hy.2.2 x (ball_subset_closedBall (ball_subset_ball hlt.le (hs hx)))
    (fun z hz => hp z (hD hz))
  exact ⟨show T y ∈ A by rwa [htx],hb ⟨x,hs hx,hp⟩⟩

/-- The same local test applies to an open ball or to the whole space. -/
theorem local_alexandrov_limit {D : Set E} {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    (hD : closedBall (0:E) R ⊆ D) (ho : IsOpen D)
    {u : ℕ → E → ℝ} (hu : ∀ i, ConvexOn ℝ D (u i)) (hc : ConvexOn ℝ D f)
    (ht : TendstoLocallyUniformlyOn u f atTop D) :
    ∃ (σ : ℕ → Measure E) (ρ : Measure E), CompactTestLimit σ ρ ∧
      IsFiniteMeasure ρ ∧ (∀ i, IsFiniteMeasure (σ i)) ∧
      (∀ A, MeasurableSet A → A ⊆ ball (0:E) r → ρ A = μ (slopeImage D f A)) ∧
      ∀ᶠ i in atTop, ∀ A, MeasurableSet A → A ⊆ ball (0:E) r →
        σ i A = μ (slopeImage D (u i) A) := by
  have hk := isCompact_closedBall (0:E) R
  have ht' := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp (ht.mono hD)
  have hv := (hc.continuousOn ho).mono hD
  obtain ⟨M,hM,hb⟩ := shared_slope_bound hlt hD hv ht'
  have hlim := compact_push_limit μ hk ⟨0,mem_closedBall_self (hr.trans hlt).le⟩
    (fun i => ((hu i).continuousOn ho).mono hD) hv ht' (isCompact_closedBall (0:E) M)
  have : IsFiniteMeasure (μ.restrict (closedBall (0:E) M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine ⟨_,_,hlim,by infer_instance,fun _ => by infer_instance,
    fun _ ha hs => local_push_mass μ hr hlt hD ho hc hM ha hs,?_⟩
  filter_upwards [hb] with i hi
  exact fun _ ha hs => local_push_mass μ hr hlt hD ho (hu i) hi ha hs
end P21481
