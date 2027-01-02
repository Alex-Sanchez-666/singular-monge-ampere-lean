import P21481.DirLocalization
import P21481.DirIntegralVariation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dir_test_lower (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hf : ContinuousOn f K)
    {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    (hz : ∀ x ∈ K, x ∉ A → f x = 0) {c : ℝ}
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      c * t ≤ ∫ y, openConjugate K (fun x => u x - t * f x) y - openConjugate K u y ∂μ) :
    c ≤ ∫ y, f (gradient (openConjugate K u) y) ∂μ := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < t n := by unfold t; positivity
  have hl (n : ℕ) : t n ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    simp
  obtain ⟨R,hr⟩ := dir_unchanged_outside hk hne hu hf ha hs hz
  apply ge_of_tendsto (dir_integral_variation μ hk hne hu hf hp
    tendsto_one_div_add_atTop_nhds_zero_nat measurableSet_closedBall
    (isCompact_closedBall (0:E) R).measure_lt_top.ne
    (fun n => hr _ (by rw [abs_of_pos (hp n)]; exact hl n)))
  filter_upwards with n
  rw [integral_div,le_div_iff₀ (hp n)]
  exact hmin _ (hp n) (hl n)

theorem dir_stationarity (ν : Measure E) (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K)
    (hmin : ∀ g : E → ℝ, ContinuousOn g K → ∀ A : Set E, IsCompact A →
      A ⊆ interior K → (∀ x ∈ K, x ∉ A → g x = 0) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫ x, g x ∂ν) * t ≤ ∫ y, openConjugate K (fun x => u x - t * g x) y -
        openConjugate K u y ∂μ)
    (hf : ContinuousOn f K) {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    (hz : ∀ x ∈ K, x ∉ A → f x = 0) :
    (∫ y, f (gradient (openConjugate K u) y) ∂μ) = ∫ x, f x ∂ν := by
  refine le_antisymm ?_ (dir_test_lower μ hk hne hu hf ha hs hz (hmin _ hf A ha hs hz))
  have hn : ∀ x ∈ K, x ∉ A → -f x = 0 := fun x hx h => by rw [hz x hx h,neg_zero]
  have he := dir_test_lower μ hk hne hu (f:=fun x => -f x) hf.neg ha hs hn
    (hmin _ hf.neg A ha hs hn)
  simpa only [integral_neg,neg_le_neg_iff] using he
end P21481
