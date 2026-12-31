import P21481.HeightAscoli
open Set Metric Filter Topology TopologicalSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem error_ascoli (F : ℕ → E → ℝ) (he : Equicontinuous F)
    {κ : ℝ} (hb : ∀ i x, |F i x| ≤ ‖x‖^κ) :
    ∃ (Z : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) Z atTop {x : E | x ≠ 0} := by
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
    refine ⟨Icc (-(‖x‖^κ)) (‖x‖^κ),isCompact_Icc,?_⟩
    rintro _ ⟨i,rfl⟩
    exact abs_le.mp (hb i x)
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self (f:=G) i))
  have h : TendstoLocallyUniformly (F ∘ φ) f atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  exact ⟨f,φ,hφ,h.tendstoLocallyUniformlyOn⟩

end P21481
