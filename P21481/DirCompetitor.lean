import P21481.DirCost
import P21481.DirLocalization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dir_difference_integrable (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) {g : E → ℝ} (hg : ContinuousOn g K)
    {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    (hz : ∀ x ∈ K, x ∉ A → g x = 0) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (fun y => openConjugate K (fun x => u x - t * g x) y -
      openConjugate K u y) μ := by
  obtain ⟨R,hr⟩ := dir_unchanged_outside hk hne hu hg ha hs hz
  have hc : Continuous (fun y => openConjugate K (fun x => u x - t * g x) y -
      openConjugate K u y) :=
    (dir_dual_continuous hk hne (u:=fun x => u x - t * g x)
      (hu.sub (continuousOn_const.mul hg))).sub (dir_dual_continuous hk hne hu)
  apply hc.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:E) R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra h
  exact hy (sub_eq_zero.mpr (hr t ht y h))

theorem dir_competitor [Nontrivial E] (hk : IsCompact K) (hne : K.Nonempty)
    (hb : ∀ x ∈ K, ‖x‖ ≤ L) (hu : ContinuousOn u K)
    (hz : ∀ x ∈ K, x ∉ interior K → u x = 0)
    (hi : Integrable (dirExcess K u) μ) {g : E → ℝ} (hg : ContinuousOn g K)
    {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    (h0 : ∀ x ∈ K, x ∉ A → g x = 0) {t : ℝ} (ht : |t| ≤ 1) :
    DirAdmissible μ (L+L) (dirExcess K (fun x => u x - t * g x)) := by
  have hv : ContinuousOn (fun x => u x - t * g x) K :=
    hu.sub (continuousOn_const.mul hg)
  refine ⟨fun y => sub_nonneg.mpr (dir_excess_nonneg hk hne hv ?_ y),
    dir_excess_lipschitz hk hne hv hb,?_⟩
  · intro x hx hx'
    simp [hz x hx hx',h0 x hx (fun h => hx' (hs h))]
  have hd := dir_difference_integrable μ hk hne hu hg ha hs h0 ht
  apply (hd.add hi).congr
  filter_upwards with y
  simp only [Pi.add_apply,dirExcess]
  ring
end P21481
