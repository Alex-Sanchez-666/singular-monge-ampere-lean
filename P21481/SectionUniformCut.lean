import P21481.SectionUniformSeparation
import P21481.SectionGapDomain
import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_uniform_cut (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hs : r < s/2) (hR : 0 < R) : ∃ δ > (0:ℝ),
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        let S := {y ∈ D | u y - u x - ⟪p,y-x⟫ < h}
        let V := sectionTilt u p (u x - ⟪p,x⟫ + h)
        IsOpen S ∧ x ∈ S ∧ closure S ⊆ ball x r ∧ closure S ⊆ D ∧
        ZeroBoundaryConvex S V ∧
        ∀ A ⊆ S, MeasurableSet A →
          μ (slopeImage S V A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ := by
  have hs' : 0 < s := by linarith
  obtain ⟨δ,hδ,hsep⟩ := section_uniform_separation μ ha hb hr hs (show 0 < R+s by positivity)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro w T v g ho hi he hu hf hm y hy q hq h hh hh' S V
  have hin : ball y (s/2) ⊆ T := by
    intro t ht
    apply hi
    rw [mem_ball]
    linarith [mem_ball.mp ht,mem_ball.mp hy,dist_triangle t y w]
  have hout : T ⊆ ball y (R+s) := by
    intro t ht
    rw [mem_ball]
    linarith [mem_ball.mp (he ht),mem_ball.mp hy,dist_triangle_right t y w]
  have hg := hsep y T v g ho hin hout hu hf hm q hq
  have hsub := (closedBall_subset_ball hs).trans hin
  obtain ⟨hop,hcl,hv⟩ := section_gap_domain (p:=q) (h:=h) ho hu.1 hsub
    (fun t ht hd => lt_of_lt_of_le (by linarith) (hg t ht hd))
  have hsT := hcl.trans (ball_subset_closedBall.trans hsub)
  refine ⟨hop,⟨hin (mem_ball_self (hr.trans hs)),by simpa using hh⟩,hcl,hsT,hv,?_⟩
  intro B hB hmeas
  have hST : S ⊆ T := subset_closure.trans hsT
  unfold V
  rw [sectionTilt_mass μ,slopeImage_restrict hu.1 hST (show B ⊆ interior S by rwa [hop.interior_eq])]
  exact hm B (hB.trans hST) hmeas
end P21481
