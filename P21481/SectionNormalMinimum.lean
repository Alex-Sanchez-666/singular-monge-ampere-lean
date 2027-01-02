import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_normal_minimum [Nontrivial E] (ha : 0 < a) (b : ℝ) (hR : 0 < R) :
    ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → ball (0:E) 1 ⊆ D → D ⊆ ball 0 R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ D, (∀ y ∈ D, u x ≤ u y) → m ≤ -u x ∧ -u x ≤ M ∧ ball x δ ⊆ D := by
  obtain ⟨M,m,_,hM,hm,_,hb⟩ := section_uniform_bounds μ ha b
    (by norm_num : (0:ℝ) < 1/2) hR
  let B := ENNReal.ofReal b * μ (ball (0:E) R)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top
  obtain ⟨δ,hδ,hi⟩ := section_depth_inradius μ hR hm hB
  refine ⟨m,M,δ,hm,hM,hδ,?_⟩
  intro S v g ho hin hout hv hf he y hy hmin
  obtain ⟨hd,hg⟩ := hb 0 S v g ho hout hv hf he
  have hz := (hg 0 (by rw [show (2:ℝ)*(1/2) = 1 by norm_num]; exact hin)).1
  have hl := (hmin 0 (hin (mem_ball_self one_pos))).trans hz
  refine ⟨by linarith,by linarith [(hd y hy).1],hi 0 S v ho hout hv ?_ y hy hl⟩
  have h := (section_density_order μ hf (Subset.refl S) ho.measurableSet
    (he S Subset.rfl ho.measurableSet)).2
  exact h.trans (show ENNReal.ofReal b * μ S ≤ B from
    mul_le_mul_of_nonneg_left (measure_mono hout) bot_le)
end P21481
