import P21481.RadialBallLower
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem ext_lower_mass (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (K : Set E) (hk : IsCompact K) (hK : K ⊆ ball (0:E) 1) :
    ∃ c > (0:ℝ), ∀ A : Set E, IsOpen A → A ⊆ K →
      ENNReal.ofReal c * μ A ≤ μ (slopeImage (extDomain X u) (extQuantile X u) A) := by
  obtain ⟨r,hr,hr1,hsub⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ ball (0:E) r := by
    rcases K.eq_empty_or_nonempty with he|hne
    · exact ⟨1/2,by norm_num,by norm_num,by simp [he]⟩
    obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨r,hzr,hr⟩ := exists_between (show ‖z‖ < 1 by simpa using hK hz)
    refine ⟨r,(norm_nonneg _).trans_lt hzr,hr,?_⟩
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact (show ‖x‖ ≤ ‖z‖ from hm hx).trans_lt hzr
  have hs := gradient_selection μ hc
  have hd := dense_slopes_of_law (gradient_measurable u) hs hfull
  obtain ⟨c,C,hc0,_,h⟩ := convex_comparison_radius hc (gradient_measurable u) hs
    hlaw hX hfull hb r hr hr1
  obtain ⟨m,hm,hmass⟩ := radial_ball_lower μ
  refine ⟨c*m,mul_pos hc0 hm,?_⟩
  intro A hA ha
  rw [ENNReal.ofReal_mul hc0.le,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hmass A hA.measurableSet (ha.trans hK))
    (show 0 ≤ ENNReal.ofReal c from bot_le)).trans
      ((h A (ha.trans hsub) hA.measurableSet).1.trans (measure_mono
        (ext_image_inside hc (fun _ hx => slopes_in_closure hc hd hX hx) (ha.trans hK))))
end P21481
