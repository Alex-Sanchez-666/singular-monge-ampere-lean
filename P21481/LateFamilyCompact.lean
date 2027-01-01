import P21481.LateFamily
import P21481.PhysicalChartSubseq
import P21481.BodyLimit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}

theorem lateFamily_compact (U : ℕ → Set (E → ℝ)) (s : ℕ → ℝ) :
    IsCompact (lateFamily U s) := by
  let _ : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  apply compact_tail_limits
  intro A h
  apply physical_chart_subseq
  intro n
  obtain ⟨i,_,f,_,t,_,hp⟩ := h n
  exact ⟨f,t,hp⟩

omit [FiniteDimensional ℝ E] in
theorem lateFamily_zero {C : C(Ioi (0:ℝ), NonemptyCompacts E)} (hc : C ∈ lateFamily U s)
    (v : Ioi (0:ℝ)) : (0:E) ∈ (C v : Set E) := by
  obtain ⟨i,f,t,A,_,_,_,hp,ha⟩ := lateFamily_sequence hc
  have ht : Tendsto (fun n => A n v) atTop (𝓝 (C v)) :=
    ((continuous_eval_const v).tendsto C).comp ha
  apply body_limit_mem ht (tendsto_const_nhds (x:=(0:E)))
  intro n
  obtain ⟨ht',hn,_,he⟩ := hp n
  change (0:E) ∈ (A n v : Set E)
  rw [he]
  refine ⟨0,?_,smul_zero _⟩
  intro z _
  rw [inner_zero_left]
  exact (sub_nonpos.mpr (hn z)).trans (mul_pos ht' (show 0 < v.val from v.property)).le

end P21481
