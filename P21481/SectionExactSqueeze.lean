import P21481.SectionCompactnessMass
import P21481.OneSided
import P21481.ExposedTest
import P21481.AffineTilt
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D A : Set E} {u : E → ℝ} {x y p : E}

theorem section_exact_squeeze {m X : ℝ≥0∞} (hm : m ≠ ⊤) {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (c-ε)*m ≤ X ∧ X ≤ ENNReal.ofReal (c+ε)*m) :
    X = ENNReal.ofReal c * m := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun ε => c-ε) (𝓝[>] 0) (𝓝 c) := by simpa using ht.const_sub c
  have hu : Tendsto (fun ε => c+ε) (𝓝[>] 0) (𝓝 c) := by simpa using ht.const_add c
  apply le_antisymm
  · apply ge_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hu) (Or.inr hm))
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (h ε he).2
  apply le_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hl) (Or.inr hm))
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (h ε he).1
end P21481
