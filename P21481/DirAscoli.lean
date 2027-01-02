import P21481.DirCost
import P21481.BoundedFamilyAscoli
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem dir_ascoli {F : ℕ → E → ℝ} (hh : ∀ n, DirAdmissible μ L (F n))
    {M : ℝ} (hb : ∀ n, F n 0 ≤ M) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ h : E → ℝ,
      (∀ x, Tendsto (fun i => F (φ i) x) atTop (𝓝 (h x))) ∧
      (∀ x, 0 ≤ h x) ∧ LipschitzWith L h ∧ h 0 ≤ M := by
  have he : Equicontinuous F := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have ht : Tendsto (fun y => (L:ℝ) * dist y x) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : E => (L:ℝ) * dist y x) := by fun_prop
      simpa using hc.tendsto x
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy n
    rw [dist_comm]
    exact ((hh n).2.1.dist_le_mul y x).trans_lt hy
  have hbd (x : E) : BddAbove (range fun n => F n x) := by
    refine ⟨M+L*‖x‖,?_⟩
    rintro _ ⟨n,rfl⟩
    have h := (hh n).2.1.dist_le_mul x 0
    rw [Real.dist_eq,dist_zero_right,abs_le] at h
    linarith [hb n]
  obtain ⟨φ,hφ,h,ht⟩ := bounded_family_ascoli F he (fun n => (hh n).1) hbd
  have hs (x : E) : Tendsto (fun i => F (φ i) x) atTop (𝓝 (h x)) :=
    ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  refine ⟨φ,hφ,h,hs,fun x => ge_of_tendsto (hs x)
    (Eventually.of_forall fun i => (hh (φ i)).1 x),?_,
    le_of_tendsto (hs 0) (Eventually.of_forall fun i => hb (φ i))⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact le_of_tendsto ((hs x).dist (hs y))
    (Eventually.of_forall fun i => (hh (φ i)).2.1.dist_le_mul x y)
end P21481
