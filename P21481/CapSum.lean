import P21481.CapTransport
open Set Metric MeasureTheory Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal
namespace P21481

theorem cap_sum {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ι : Type*} [Fintype ι] (G : ι → Set X) {B A H C : Set X}
    (hf : ν B ≠ ∞) (hc : B ⊆ (A ∪ H) ∪ ⋃ j, G j)
    (ha : ν A ≤ ENNReal.ofReal (2/3) * ν B)
    (hh : ν H ≤ ENNReal.ofReal (1/6) * ν B)
    {w : ℝ} (hw : 0 < w) (hg : ∀ j, ENNReal.ofReal w * ν (G j) ≤ ν C) :
    ENNReal.ofReal (w*(1/6)) * ν B ≤ (Fintype.card ι : ℝ≥0∞)*ν C := by
  have h : ν B ≤ ENNReal.ofReal (5/6) * ν B + ∑ j, ν (G j) := by
    apply (measure_mono hc).trans
    apply (measure_union_le _ _).trans
    apply add_le_add _ (measure_iUnion_fintype_le ν G)
    apply (measure_union_le _ _).trans
    apply (add_le_add ha hh).trans
    rw [← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h1 : ENNReal.ofReal (1/6) * ν B ≤ ∑ j, ν (G j) := by
    by_cases ht : ∑ j, ν (G j) = ∞
    · rw [ht]; exact le_top
    have he := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_add (by finiteness) ht,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at he
    apply (ENNReal.toReal_le_toReal (by finiteness) ht).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
    linarith
  rw [ENNReal.ofReal_mul hw.le,mul_assoc]
  apply (mul_le_mul_of_nonneg_left h1 bot_le).trans
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun j _ => hg j)).trans (by simp)
end P21481
