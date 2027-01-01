import P21481.UniformAxisBall
import P21481.LeastAxisProfile
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem late_centered_projection [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {B : ℝ} (hb : 0 < B)
    (hp : ∀ i, (u i).Pinched (ε i)) {ξ : ℝ} (hx : 0 < ξ)
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    let U := fun i => rotatedInputs (u i)
    ∃ (s : ℕ → ℝ) (k : Fin (Module.finrank ℝ E)), (∀ i, 0 < s i) ∧ 0 < k.val ∧
      (∃ X ∈ lateFamily U s, longDimension X = k.val) ∧
      (∀ Y ∈ lateFamily U s, k.val ≤ longDimension Y) ∧
      ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
        ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L (Module.finrank ℝ E)) (a : E),
          let K := sectionAt univ f t
          closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
          p.l k / p.l 0 ≤ η →
          (closedBall 0 ((1/4) * diam K) ⊆ (longPlane p.w k.val).orthogonalProjectionOnto '' K) ∧
          ∀ j < k, (1/4) * diam K ≤ B * p.l j := by
  intro U
  obtain ⟨s,k,hs,hk,hX,hmin,hprof⟩ := least_axis_profile alex bl bm' u he ht bm hd hp hx hl
  have hr (X) (h : X ∈ lateFamily U s) (h' : longDimension X = k.val) :
      (X baseHeight : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype '' closedBall 0 (1/2) := by
    simpa only [show baseHeight.val = 1 from rfl,Real.one_rpow,mul_one] using
      (hprof X h h').1 baseHeight
  obtain ⟨N,T,hT,η,hη,hu⟩ := uniform_axis_ball k hs hb hmin hr
  refine ⟨s,k,hs,hk,hX,hmin,N,T,hT,η,hη,?_⟩
  intro i hi f hf t hti L p a K hin hout hsmall
  obtain ⟨v,hv,hpin,_⟩ := rotated_input_data _ (hp i) hf
  have ht' := (mul_pos (zero_lt_one.trans hT) (hs i)).trans_le hti
  have hchart : ∃ A, PhysicalChart f t A := by
    rw [← hv]
    exact physical_chart_exists ht' v.nonneg (v.section_diameter_positive (he i) hpin)
  have hbd : Bornology.IsBounded K := by
    unfold K
    rw [← hv]
    exact (sectionAt_isCompact one_pos ht'.le (subset_univ _)
      ((v.convex.continuousOn isOpen_univ).mono (subset_univ _))).isBounded
  exact hu i hi f hf t hti hchart L p a hbd hin hout hsmall

end P21481
