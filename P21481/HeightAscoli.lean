import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Equicontinuity
import P21481.Sections
open Set Metric Filter Topology TopologicalSpace
namespace P21481

theorem height_ascoli {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (F : ℕ → Ioi (0:ℝ) → Y) (he : Equicontinuous F)
    (hb : ∀ x, ∃ Q, IsCompact Q ∧ ∀ i, F i x ∈ Q) :
    ∃ (f : C(Ioi (0:ℝ),Y)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (F ∘ φ) f atTop := by
  let : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  let G : ℕ → C(Ioi (0:ℝ),Y) := fun i => ⟨F i,he.continuous i⟩
  let : T2Space (UniformOnFun (Ioi (0:ℝ)) Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range G)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(Ioi (0:ℝ),Y) => (f : Ioi (0:ℝ) → Y))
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
