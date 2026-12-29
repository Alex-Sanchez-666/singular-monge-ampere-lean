import P21481.LocalSlopeBound
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem ext_upper_mass (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (hne : X.Nonempty) {e : E} (he : e ∈ interior (extDomain X u)) (he0 : e ≠ 0) :
    ∃ V ∈ 𝓝 e, ∃ C > (0:ℝ), ∀ A : Set E, IsOpen A → A ⊆ V →
      μ (slopeImage (extDomain X u) (extQuantile X u) A) ≤ ENNReal.ofReal C * μ A := by
  obtain ⟨r,m,L,hr,_,hL,hrad⟩ := radial_local_bounds μ he0
  obtain ⟨V,hV,hD,M,hM,hbound⟩ := slopes_locally_bounded (ext_convex u hne) he
  have hac : (rankLaw μ).map (gradient u) ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨c,C,hc0,hcC,hp⟩ := hb M (by positivity)
  let O := closure X ∩ ball (0:E) M
  have hden : ∀ A, MeasurableSet A → A ⊆ O →
      ENNReal.ofReal c * μ A ≤ (rankLaw μ).map (gradient u) A ∧
      (rankLaw μ).map (gradient u) A ≤ ENNReal.ofReal C * μ A := by
    intro A hA hsub
    have hn : ∀ᵐ y ∂μ, y ∉ frontier X := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hX.addHaar_frontier μ
    have bounds : ∀ᵐ y ∂μ.restrict A, c ≤ p y ∧ p y ≤ C := by
      filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hn, ae_restrict_of_ae hp]
        with y hy hy' hpy
      have he : y ∈ interior X := by
        by_contra h
        exact hy' ⟨(hsub hy).1,h⟩
      exact hpy ⟨interior_subset he,(hsub hy).2⟩
    rw [hlaw, withDensity_apply _ hA, ← setLIntegral_const, ← setLIntegral_const]
    exact ⟨lintegral_mono_ae (bounds.mono fun _ h => ENNReal.ofReal_le_ofReal h.1),
      lintegral_mono_ae (bounds.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)⟩
  refine ⟨V ∩ closedBall e r,inter_mem hV (closedBall_mem_nhds e hr),c⁻¹*L,by positivity,?_⟩
  intro A hA ha
  have hv := ha.trans inter_subset_left
  have hs := hv.trans hD
  have hin : slopeImage (extDomain X u) (extQuantile X u) A ⊆ O := by
    rintro z ⟨x,hx,hz⟩
    exact ⟨ext_slopes_in_closure hne hX (hs hx) hz,hbound ⟨x,hv hx,hz⟩⟩
  have lo := (local_measure_comparison_all_sets
    (isClosed_closure.measurableSet.inter measurableSet_ball) hden hin).1
  have hi := ext_image_mass_le hc hlaw ho hX hfull hb hs
  rw [transport_inverse hc (gradient_measurable u) hac (gradient_selection μ hc)
    (hA.measurableSet.inter measurableSet_ball) inter_subset_right] at hi
  have h := lo.trans (hi.trans ((measure_mono inter_subset_left).trans
    (hrad A hA.measurableSet (ha.trans inter_subset_right)).2))
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal c⁻¹ from bot_le)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hc0.ne',
    ENNReal.ofReal_one,one_mul] at ht
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact ht
end P21481
