import P21481.LongDimension
import P21481.LeastDimensionFillsSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem least_projected_full {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    {A : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (ha : A ∈ lateFamily U s)
    (hmin : ∀ B ∈ lateFamily U s, longDimension A ≤ longDimension B)
    (hd : ∀ B ∈ lateFamily U s, LongDomain (longDimension B) (sectionDomain B))
    (W : Submodule ℝ E)
    {O : Set W} (ho : IsOpen O) (hn : O.Nonempty) (hc : Convex ℝ O)
    (he : sectionDomain A = closure (W.subtype '' O)) : O = univ := by
  have heq : longDimension A = Module.finrank ℝ W := by
    rw [longDimension,sectionDomain_span W W.closed_of_finiteDimensional ho hn he]
  refine least_dimension_fills_space ha W ?_ ho hn hc he
  exact fun B hB => ⟨_,heq.ge.trans (hmin B hB),hd B hB⟩

end P21481
