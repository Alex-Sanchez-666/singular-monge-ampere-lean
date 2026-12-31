import P21481.IntegratedMassAC
import P21481.PolarMassAC
import P21481.PolarMassMonoFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import P21481.LimitSupportMono
import P21481.NestedLimitSections
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem limit_functional_ac (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (β γ : ℝ) {a b : ℝ} (ha₀ : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (limitFunctional μ α B β γ) a b := by
  obtain ⟨hp,hf⟩ := polar_mass_mono_finite μ hn h0 hc hb A B ha hA hs h hσ
  have hP := polar_mass_ac α B (limit_support_mono u A B ha hA) hp hf ha₀ hab
  have hI := integrated_mass_ac μ B (limit_section_nested u A B ha hA) ha₀ hab
  have hx (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha₀.trans_le hx.1
  have hc₁ : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (uIcc a b) :=
    contDiffOn_id.inv (fun x h' => (hx x h').ne')
  have hc₂ : ContDiffOn ℝ 1 (fun x : ℝ => (x ^ γ)⁻¹) (uIcc a b) :=
    (contDiffOn_id.rpow_const_of_ne (p := γ) (fun x h' => (hx x h').ne')).inv
      (fun x h' => (Real.rpow_pos_of_pos (hx x h') γ).ne')
  have ht := (hc₂.absolutelyContinuousOnInterval.const_mul (1+γ)).mul
    ((hI.mul hc₁.absolutelyContinuousOnInterval).add (hP.const_mul (β^2)⁻¹))
  apply ht.congr
  intro x _
  simp only [Pi.mul_apply,Pi.add_apply,limitFunctional,heightValue,polarMass,div_eq_mul_inv]
  ring

end P21481
