import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem bounded_family_ascoli (F : ℕ → E → ℝ) (he : Equicontinuous F)
    (hn : ∀ i x, 0 ≤ F i x) (hb : ∀ x, BddAbove (range fun i => F i x)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Z : E → ℝ,
      TendstoLocallyUniformly (F ∘ φ) Z atTop := by
  let G : ℕ → C(E,ℝ) := fun i => ⟨F i,he.continuous i⟩
  let : T2Space (UniformOnFun E ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range G)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(E,ℝ) => (f : E → ℝ))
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
    obtain ⟨M,hM⟩ := hb x
    refine ⟨Icc 0 M,isCompact_Icc,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨hn i x,hM ⟨i,rfl⟩⟩
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self (f:=G) i))
  exact ⟨φ,hφ,f,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩

end P21481
