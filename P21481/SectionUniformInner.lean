import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_uniform_inner (ha : 0 < a) (hs : 0 < s) (hR : 0 < R) (b : ℝ) :
    ∃ K > (0:ℝ),
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h →
        ball x (min (s/4) (h/K)) ⊆ {y ∈ D | u y - u x - ⟪p,y-x⟫ < h} := by
  obtain ⟨_,_,K,_,_,hK,hb⟩ := section_uniform_bounds μ ha b
    (show 0 < s/8 by positivity) hR
  refine ⟨2*K,by positivity,?_⟩
  intro w T v g ho hi he hu hf hm y hy q hq h _ t ht
  have hd := lt_min_iff.mp (mem_ball.mp ht)
  have hsub (l : E) (hl : dist l y < s/4) : ball l (2*(s/8)) ⊆ T := by
    intro j hj
    apply hi
    rw [mem_ball]
    linarith [mem_ball.mp hj,mem_ball.mp hy,dist_triangle j l y,dist_triangle j y w]
  have hty := hsub t hd.1
  have htT := hty (mem_ball_self (by positivity))
  obtain ⟨p',hp'⟩ := slopes_nonempty ho hu.1 htT
  have hbound := (hb w T v g ho he hu hf hm).2
  have h1 := (hbound y (hsub y (by rw [dist_self]; positivity))).2 q hq
  have h2 := (hbound t hty).2 p' hp'
  have hi' := (real_inner_le_norm (p'-q) (t-y)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le p' q).trans
      (show ‖p'‖ + ‖q‖ ≤ 2*K by linarith)) (norm_nonneg _))
  rw [inner_sub_left,← dist_eq_norm] at hi'
  have hl := hp' y (hi (ball_subset_ball (half_lt_self hs).le hy))
  rw [← neg_sub t y,inner_neg_right] at hl
  exact ⟨htT,by linarith [(lt_div_iff₀ (by positivity : 0 < 2*K)).mp hd.2]⟩
end P21481
