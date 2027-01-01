import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem real_local_limit_subsequences {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (f : ℝ → X → ℝ) (g : X → ℝ)
    (h : ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop →
      ∃ φ : ℕ → ℕ, TendstoLocallyUniformly (fun i => f (t (φ i))) g atTop) :
    TendstoLocallyUniformly f g atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  have hb := frequently_atTop.mp (not_eventually.mp hn)
  choose t ht hbad using fun n : ℕ => hb ((n:ℝ)+1)
  have hp (n) : 0 < t n := lt_of_lt_of_le (by positivity) (ht n)
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ n+1 by linarith).trans (ht n))
      tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ⟩ := h t hp ht'
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hφ K hK
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  exact hbad (φ i) hi

end P21481
