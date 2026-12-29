import P21481.BallLaw
import P21481.BallGeometry
import P21481.BallDifferentiable
import P21481.InverseConstruction
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E]

/-- The centered ball realizes the zero-dimensional normal cone in the range theorem. -/
theorem ball_realization {n : ℕ} (he : Module.finrank ℝ E = n+1) :
    let B := ball (0:E) 1
    let p := fun _ : E => (μ.real B)⁻¹
    let u := supportConjugate B (ballInverse n)
    RealizedTransport μ B (ballInverse n) (ballRank n) p ∧
      IsOpen B ∧ Bornology.IsBounded B ∧ StrictConvex ℝ (closure B) ∧
      ContDiffOn ℝ ⊤ p B ∧ (∃ c : ℝ, 0 < c ∧ ∀ y ∈ B, p y = c) ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals B (gradient u 0))) = 0 ∧
      gradient (dualBall u) '' B = B := by
  intro B p u
  have hB : Bornology.IsBounded B := isBounded_ball
  have h0 : ballInverse n (0:E) = 0 := by simp [ballInverse]
  have hn : ∀ y ∈ B, 0 ≤ ballInverse n y := by intros; unfold ballInverse; positivity
  have hcv := support_conjugate_convex hB h0 hn
  have hlaw := ball_gradient_law μ he
  have hf := supported_density_full μ (p:=p) (X:=B) isOpen_ball
  have hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ B := by rw [hlaw]; exact hf
  have hprob : IsProbabilityMeasure ((rankLaw μ).map (gradient u)) :=
    (Measure.isProbabilityMeasure_map_iff (gradient_measurable u).aemeasurable).mpr
      (rankLaw_probability μ)
  rw [hlaw] at hprob
  obtain ⟨m,hm⟩ := median_of_convex_support hcv (gradient_measurable u)
    (gradient_selection μ hcv) hlaw (convex_ball _ _) hfull (by
      intro M _
      refine ⟨(μ.real B)⁻¹,(μ.real B)⁻¹,ball_density_pos μ,le_rfl,Filter.Eventually.of_forall ?_⟩
      intro y hy
      rw [indicator_of_mem hy.1]
      exact ⟨le_rfl,le_rfl⟩)
  obtain ⟨hu,hz⟩ := support_conjugate_origin hB h0 hn
  have he : (0:E) = m := by rwa [hm,mem_singleton_iff] at hz
  subst m

  have hs : ∀ y ∈ B, ballRank n y ∈ slopes (insert 0 B) (ballInverse n) y :=
    fun y _ => ballRank_support n y
  have hF := constructed_rank isOpen_ball hB h0 hn (ballRank_maps n) hs
    (fun y _ => ballInverse_diff n y)
  have hg : gradient u 0 = 0 := (singleton_at_point isOpen_ball hcv
    (mem_ball_self one_pos) hm).2.1
  refine ⟨⟨hprob,hf,hcv,hu,hlaw,hm,hg,constructed_dual hB h0 hn (ballRank_maps n) hs,
    hF,hF.image_eq⟩,isOpen_ball,hB,ball_closure_strict,contDiffOn_const,
    ⟨_,ball_density_pos μ,fun _ _ => rfl⟩,?_,hF.image_eq.trans (ballRank_image n)⟩
  rw [hg,interior_normal_zero isOpen_ball (mem_ball_self one_pos)]
  simp
end P21481
