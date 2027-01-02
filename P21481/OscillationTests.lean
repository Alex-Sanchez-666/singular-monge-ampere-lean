import P21481.OscillationZoom
import P21481.MedianRelativeTests
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem oscillation_tests {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} {b : ℝ}
    (hi : ∀ r < (1:ℝ), IntegrableOn (fun y => |p y-b|) (X ∩ ball m r) μ)
    (he : ∀ ε > (0:ℝ), ∃ r ∈ Ioo (0:ℝ) 1, medianMeanError μ X p m b r < ε) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) ∧ MedianWeakStar μ X p m b s atTop := by
  let T := fun n : ℕ => (n:ℝ)+1
  have ht (n : ℕ) : 0 < T n := by unfold T; positivity
  choose r hr he' using fun n : ℕ => he (1 / (T n^Module.finrank ℝ E*T n))
    (by have := ht n; positivity)
  let s := fun n => r n/T n
  have ht' : Tendsto (fun n => 1/T n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    have hsp (n : ℕ) : 0 < s n := div_pos (hr n).1 (ht n)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hsp⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun n => (hsp n).le) (fun n => div_le_div_of_nonneg_right (hr n).2.le (ht n).le)
  refine ⟨s,hs,?_⟩
  obtain ⟨C,hC,h⟩ := median_error_bound ho hp hz hb m b hs
  intro f hf hk
  refine median_strong_tests (q:=fun i x =>
    p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x)) hC h ?_ hf hk
  intro R _
  have hlim := ht'.mul_const (μ.real (ball (0:E) 1))
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  have hR : R ≤ T n := hn.trans (le_add_of_nonneg_right zero_le_one)
  exact oscillation_zoom ho hz (hr n).1 (ht n) hR (hi _ (hr n).2) (he' n)
end P21481
