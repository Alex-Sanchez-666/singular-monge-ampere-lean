import P21481.DirMinSequence
import P21481.DirLowerCost
import P21481.DirAscoli
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
variable [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]

/-- The conjugate excess functional attains its infimum without
any smoothness or strict convexity of the domain. -/
theorem dir_minimum [Nontrivial E] (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hne : S.Nonempty) (hc : Convex ℝ S) (L : ℝ≥0) :
    ∃ h : E → ℝ, DirAdmissible μ L h ∧
      ∀ k, DirAdmissible μ L k → dirCost μ ν (closure S) h ≤ dirCost μ ν (closure S) k := by
  obtain ⟨F,M,B,a,hh,hm,hi,ht,ha⟩ := dir_minimizing_sequence μ ν ho hb hne hc L
  obtain ⟨φ,hφ,h,hs,hn,hl,_⟩ := dir_ascoli μ hh hm
  obtain ⟨b,_,ψ,hψ,he⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => ∫ y, F (φ i) y ∂μ) (fun i => hi (φ i))
  have hh' := dir_cost_lower μ ν ho hb hne hc
    (F:=fun i => F (φ (ψ i))) (fun i => hh _) (fun i => hm _)
    (fun x => (hs x).comp hψ.tendsto_atTop) hn hl
    (ht.comp (hφ.comp hψ).tendsto_atTop) he
  exact ⟨h,hh'.1,fun k hk => hh'.2.trans (ha k hk)⟩
end P21481
