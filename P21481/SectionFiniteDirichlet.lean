import P21481.DirichletProof
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_finite_dirichlet (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hn : D.Nonempty) (hc : Convex ℝ D) (ν : Measure E) [IsFiniteMeasure ν]
    (hz : ν Dᶜ = 0) :
    ∃ v : E → ℝ, ZeroBoundaryConvex D v ∧
      ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D v A) = ν A := by
  obtain ⟨R,hr,hR⟩ := hb.isCompact_closure.isBounded.exists_pos_norm_le
  let L : ℝ≥0 := ⟨R,hr.le⟩
  obtain ⟨k,hk,hm⟩ := dir_minimum μ ν ho hb hn hc (L+L)
  have hv := dir_primal_convex hb.isCompact_closure hc.closure hk.1
  have ht := dir_primal_continuous μ ho hb hc hn hk.1 hk.2.2 hk.2.1.uniformContinuous
  exact ⟨dirPrimal (closure D) k,⟨hv.subset subset_closure hc,ht,
    fun _ hx => dir_zero_trace μ ho hb hc hn hk.1 hk.2.2 hk.2.1.uniformContinuous hx⟩,
    dir_euler_measure μ ho hb hn ν ht hv (dir_minimal_variation μ ν ho hb hn hc (L:=L) hR hk hm hz)⟩

theorem section_constant_dirichlet (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hn : D.Nonempty) (hc : Convex ℝ D) (c : ℝ) :
    ∃ v : E → ℝ, ZeroBoundaryConvex D v ∧
      ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D v A) = ENNReal.ofReal c * μ A := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top⟩
  obtain ⟨v,hv,he⟩ := section_finite_dirichlet μ ho hb hn hc
    (Real.toNNReal c • μ.restrict D) (by
      rw [Measure.smul_apply,Measure.restrict_apply ho.measurableSet.compl,compl_inter_self,
        measure_empty,smul_zero])
  refine ⟨v,hv,?_⟩
  intro A hs hA
  rw [he A hs hA,Measure.smul_apply,Measure.restrict_apply hA,inter_eq_self_of_subset_left hs,
    ENNReal.smul_def,smul_eq_mul]
  rfl
end P21481
