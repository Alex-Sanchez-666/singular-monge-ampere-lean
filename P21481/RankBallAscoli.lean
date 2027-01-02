import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Equicontinuity
import P21481.Sections
open Set Metric Filter Topology TopologicalSpace
namespace P21481

theorem rank_ball_ascoli {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (F : ℕ → ↥(ball (0:E) 1) → ℝ) (he : Equicontinuous F)
    (hb : ∀ x, ∃ Q, IsCompact Q ∧ ∀ i, F i x ∈ Q) :
    ∃ (f : C(↥(ball (0:E) 1),ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (F ∘ φ) f atTop := by
  let : LocallyCompactSpace (↥(ball (0:E) 1)) := isOpen_ball.locallyCompactSpace
  let G : ℕ → C(↥(ball (0:E) 1),ℝ) := fun i => ⟨F i,he.continuous i⟩
  let : T2Space (UniformOnFun (↥(ball (0:E) 1)) ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range G)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(↥(ball (0:E) 1),ℝ) => (f : ↥(ball (0:E) 1) → ℝ))
      (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      apply Equicontinuous.equicontinuousOn
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (he x) ε hε] with y hy
      rintro ⟨_,i,rfl⟩
      exact hy i
    intro _ _ x _
    obtain ⟨Q,hQ,h⟩ := hb x
    refine ⟨Q,hQ,?_⟩
    rintro _ ⟨i,rfl⟩
    exact h i
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self (f:=G) i))
  exact ⟨f,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩
end P21481
