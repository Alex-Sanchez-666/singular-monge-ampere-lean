import P21481.ScalarViewData
import P21481.ScalarSectionBound
import P21481.StrictPolarMass
import P21481.ScalarCoordinates
import P21481.ScalarMeasureLimit
import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E]

/-- From the original pinching bounds and scalar Hausdorff convergence,
recover both the radius and the original functional at the chosen heights. -/
theorem scalar_section_limits (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : ℕ → E → ℝ) (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (u i) S))
    {ε t : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i)
    (hm : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hγ : γ = 1-β)
    (hd : 1 < Module.finrank ℝ E)
    (hc : ∀ i, ConvexOn ℝ univ (u i)) (hn : ∀ i x, 0 ≤ u i x) (h0 : ∀ i, u i 0 = 0)
    (K : ℕ → NonemptyCompacts E) (hk : ∀ i, (K i:Set E) = sectionAt univ (u i) (t i))
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i v, 0 < v → (A i v:Set E) = (t i ^ β)⁻¹ • sectionAt univ (u i) (t i*v))
    (hA : ∀ v > 0, Tendsto (fun i => A i v) atTop (𝓝 (B v)))
    (hB : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    {r : ℝ} (hr : 0 < r) (h : ∀ v > 0, (B v:Set E) = closedBall 0 (r * v ^ β)) :
    r = (((Module.finrank ℝ E:ℝ)+1) / μ.real (ball (0:E) 1)) ^ β ∧
    Tendsto (fun i => sectionFunctional μ (ν i) (u i) (K i) β γ (t i)) atTop
      (𝓝 (heightValue β γ 1 (∫⁻ v in Ioo (0:ℝ) 1, μ (B v:Set E))
        (singularRadialMeasure μ {x | bodyGain (B 1) x 0 < 1}))) := by
  let f := fun i x => u i (t i ^ γ • x) / t i
  obtain ⟨σ,hs,hσ,hsec,hfun⟩ := scalar_view_data μ u ν hν he ht hm hβ hγ
  have hfa (i v) (hv : 0 < v) : (A i v:Set E) = sectionAt univ (f i) v :=
    (ha i v hv).trans (hsec i v).symm
  have hfn (i x) : 0 ≤ f i x := div_nonneg (hn i _) (ht i).le
  have hf0 (i) : f i 0 = 0 := by simp [f,h0]
  have hfc (i) : ConvexOn ℝ univ (f i) := scalar_convex (hc i) _ (ht i)
  have hz (i) : (0:E) ∈ (A i 1:Set E) := by
    rw [hfa i 1 one_pos]
    intro z _
    rw [inner_zero_left]
    linarith [hfn i z]
  obtain ⟨C,hC⟩ := scalar_section_bound _ (hA 1 one_pos) hz
  have hb (i) : sectionAt univ (f i) 1 ⊆ closedBall 0 C := by
    rw [← hfa i 1 one_pos]
    exact hC i
  constructor
  · rw [hβ] at h ⊢
    exact scalar_section_radius μ hd f hfn hf0 hb A B hfa hA hB hfc σ hs hσ hr h
  obtain ⟨α,hα⟩ := reference_angular μ hd
  rw [strict_polar_mass hα (B 1) one_pos]
  refine (normalized_functional_limit μ hfn hf0 hfc hb A B hfa hA hs hα hσ β γ one_pos).congr'
    (Eventually.of_forall fun i => ?_)
  have hi : (A i 1:Set E) = (t i ^ β)⁻¹ • (K i:Set E) := by
    rw [ha i 1 one_pos,mul_one,hk]
  simpa only [mul_one] using (hfun i 1 one_pos (K i) (A i 1) hi).symm

end P21481
