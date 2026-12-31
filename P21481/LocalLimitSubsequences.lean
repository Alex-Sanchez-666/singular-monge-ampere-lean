import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem local_limit_subsequences {X : Type*} [MetricSpace X] (A : ℕ → ℝ → X) (B : ℝ → X)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      TendstoLocallyUniformlyOn (fun i => A (φ (ψ i))) B atTop (Ioi 0)) :
    TendstoLocallyUniformlyOn A B atTop (Ioi 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
  intro K hk hc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,hψ⟩ := h φ hφ
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp (hψ.mono hk)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  exact hbad (ψ i) hi

end P21481
