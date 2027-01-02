import P21481.DirMinimum
import P21481.DirMinimalVariation
import P21481.DirEulerEquation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Zero-boundary Dirichlet existence with the original neighborhood
data and equality on every measurable subset of the given open set. -/
theorem alexandrov_dirichlet_proved : AlexandrovDirichlet μ := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    intro S _ _ hn _ D _ hs W hw
    have hS : S = univ := eq_univ_iff_forall.mpr fun x => by
      obtain ⟨z,hz⟩ := hn
      rwa [Subsingleton.elim x z]
    have hD : D = univ := eq_univ_iff_forall.mpr fun x =>
      hs (subset_closure (show x ∈ S by simp [hS]))
    subst S D
    exact ⟨W,⟨hw,by simpa using hw.continuousOn isOpen_univ,by simp⟩,
      fun _ _ _ => rfl⟩
  | inr h =>
    apply dirichlet_of_variational_existence μ
    intro S ho hb hn hc ν hν hz
    obtain ⟨R,hr,hR⟩ := hb.isCompact_closure.isBounded.exists_pos_norm_le
    let L : ℝ≥0 := ⟨R,hr.le⟩
    obtain ⟨k,hk,hm⟩ := dir_minimum μ ν ho hb hn hc (L+L)
    exact ⟨dirPrimal (closure S) k,dir_primal_convex hb.isCompact_closure hc.closure hk.1,
      dir_primal_continuous μ ho hb hc hn hk.1 hk.2.2 hk.2.1.uniformContinuous,
      fun _ hx => dir_zero_trace μ ho hb hc hn hk.1 hk.2.2 hk.2.1.uniformContinuous hx,
      dir_minimal_variation μ ν ho hb hn hc (L:=L) hR hk hm hz⟩
end P21481
