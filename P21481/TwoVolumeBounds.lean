import P21481.HeightLimit
import P21481.LimitFunctionalBounds
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem two_volume_bounds (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β) (hg0 : 0 ≤ γ)
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ)
    (hi : (interior (B 1 : Set E)).Nonempty) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
      (∀ v : ℝ, 1 ≤ v → μ.real (B v : Set E) ≤ L * v ^ γ) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 → l * v ^ γ ≤ μ.real (B v : Set E)) := by
  let a := (1+γ) * (1/2:ℝ)^(Module.finrank ℝ E+1)
  let b := (1+γ) * (1+1/β^2)
  let P := limitFunctional μ α B β γ
  have ha' : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  have hanti := (height_limit u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hd).1
  have hcomp (v : ℝ) (hv : 0 < v) :=
    limit_functional_bounds μ hn h0 hc hb A B ha hA hs h hσ β hg0 hv
  have hm : 0 < μ.real (B 1 : Set E) :=
    ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos μ hi).trans_le
      (measure_mono interior_subset))) (B 1).isCompact.measure_lt_top.ne
  have hp : 0 < P 1 := by
    have he := (hcomp 1 one_pos).1
    rw [Real.one_rpow,div_one] at he
    exact (mul_pos ha' hm).trans_le he
  refine ⟨P 1 / b,P 1 / a,div_pos hp hb',div_pos hp ha',?_,?_⟩
  · intro v hv
    have hv' := zero_lt_one.trans_le hv
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hv' γ)).mp
    rw [le_div_iff₀ ha',mul_comm]
    exact (hcomp v hv').1.trans (hanti (by simp) hv' hv)
  intro v hv hv'
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hv γ)).mp
  rw [div_le_iff₀ hb',mul_comm]
  exact (hanti hv (by simp) hv').trans (hcomp v hv).2

end P21481
