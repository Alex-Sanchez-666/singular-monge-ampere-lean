import P21481.SectionUniformMidpoint
import P21481.SectionRecenter
import P21481.SectionRadialGap
import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_uniform_separation (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hs : r < s) (hR : 0 < R) : ∃ δ > (0:ℝ),
    ∀ (x : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball x s ⊆ D → D ⊆ ball x R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ p ∈ slopes D u x, ∀ y ∈ D, r ≤ dist y x → δ ≤ u y - u x - ⟪p,y-x⟫ := by
  obtain ⟨δ,hδ,hsep⟩ := section_uniform_midpoint μ ha hb hr hs hR
  refine ⟨δ,hδ,?_⟩
  intro w S v g ho hi he hu hf hm q hq y hy hd
  let T := (fun t => t+w) ⁻¹' S
  let V := fun t => v (t+w)
  have hin : ball (0:E) s ⊆ T := by
    intro t ht
    apply hi
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using ht
  have hout : T ⊆ ball (0:E) R := by
    intro t ht
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using he (show t+w ∈ S from ht)
  have hz := section_recenter_zero hu w
  have hm' := hsep T V (fun t => g (t+w)) (ho.preimage (show Continuous (fun t : E => t+w) by fun_prop)) hin hout hz
    (fun t ht => hf (t+w) ht) (fun _ hA ha' => section_recenter_mass μ w hm hA ha')
  have hq' : q ∈ slopes T V 0 := (section_recenter_slope w).mpr (by rw [zero_add]; exact hq)
  have hmem : y-w ∈ T := by change y-w+w ∈ S; rwa [sub_add_cancel]
  have hdist : r ≤ dist (y-w) 0 := by simpa [dist_eq_norm] using hd
  have aux : ∀ t ∈ sphere (0:E) r, δ ≤ V t - V 0 - ⟪q,t-0⟫ := by
    intro t ht
    have ht' := hin (closedBall_subset_ball hs (sphere_subset_closedBall ht))
    have hmid : (1/2:ℝ) • t ∈ T := by
      simpa [T] using hz.1.1 (hin (mem_ball_self (hr.trans hs))) ht'
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hl := hq' _ hmid
    rw [sub_zero,real_inner_smul_right] at hl
    rw [sub_zero]
    linarith [hm' t ht]
  simpa [V] using section_radial_gap hr hz.1 (hin (mem_ball_self (hr.trans hs))) hq'
    aux hmem hdist
end P21481
