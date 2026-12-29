import P21481.DualSlopeMass
import P21481.MedianFiber
import P21481.FullSupport
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}


theorem dual_local_bounds (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {y x : E} (hy : y ∈ X) (hx : x ∈ ball (0:E) 1) (hx0 : x ≠ 0)
    (hs : slopes univ (dualBall u) y = {x}) :
    ∃ R c C : ℝ, 0 < R ∧ 0 < c ∧ 0 < C ∧ closedBall y R ⊆ (univ : Set E) ∧
      ∀ A : Set E, IsOpen A → A ⊆ closedBall y R →
        μ (slopeImage univ (dualBall u) A) ≠ ⊤ ∧
        c * μ.real A ≤ μ.real (slopeImage univ (dualBall u) A) ∧
        μ.real (slopeImage univ (dualBall u) A) ≤ C * μ.real A := by
  obtain ⟨r,l,L,hr,hl,hL,hrank⟩ := radial_local_bounds μ hx0
  obtain ⟨s,hs0,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hx) (closedBall_mem_nhds x hr))
  have hn := (singleton_at_point isOpen_univ (dual_convex hc) (mem_univ y) hs).2.2 s hs0
  have hy' : y ∈ ball (0:E) (‖y‖+1) := by simp
  obtain ⟨R,hR,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((ho.inter isOpen_ball).mem_nhds ⟨hy,hy'⟩) hn)
  obtain ⟨c,C,hc0,hcC,hp⟩ := hb (‖y‖+1) (by positivity)
  have hC := hc0.trans_le hcC
  refine ⟨R,L⁻¹*c,l⁻¹*C,hR,by positivity,by positivity,subset_univ _,?_⟩
  intro A hA hAs
  let S := slopeImage univ (dualBall u) A
  have hS : S ⊆ ball (0:E) 1 ∩ closedBall x r := by
    rintro z ⟨w,hw,hz⟩
    apply hsub
    rw [mem_closedBall,dist_eq_norm]
    exact (hD (hAs hw)).2 z hz
  obtain ⟨lo,hi⟩ := local_measure_comparison_all_sets measurableSet_closedBall
    hrank (hS.trans inter_subset_right)
  have he : singularRadialMeasure μ S = μ.withDensity (fun y => ENNReal.ofReal (p y)) A := by
    have h := dual_slope_mass μ hc hA.measurableSet
    rw [hlaw,rankLaw,Measure.restrict_apply' measurableSet_ball,
      inter_eq_self_of_subset_left (hS.trans inter_subset_left)] at h
    exact h
  have hd : ∀ᵐ z ∂μ.restrict A, c ≤ p z ∧ p z ≤ C := by
    filter_upwards [ae_restrict_mem hA.measurableSet,ae_restrict_of_ae hp] with z hz hpz
    exact hpz (hD (hAs hz)).1
  have hbnd : ENNReal.ofReal c * μ A ≤ singularRadialMeasure μ S ∧
      singularRadialMeasure μ S ≤ ENNReal.ofReal C * μ A := by
    rw [he,withDensity_apply _ hA.measurableSet,← setLIntegral_const,← setLIntegral_const]
    exact ⟨lintegral_mono_ae (hd.mono fun _ h => ENNReal.ofReal_le_ofReal h.1),
      lintegral_mono_ae (hd.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)⟩
  have lower := mul_le_mul_of_nonneg_left (hbnd.1.trans hi) (show 0 ≤ ENNReal.ofReal L⁻¹ from bot_le)
  have upper := mul_le_mul_of_nonneg_left (lo.trans hbnd.2) (show 0 ≤ ENNReal.ofReal l⁻¹ from bot_le)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one,one_mul] at lower
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hl.ne',ENNReal.ofReal_one,one_mul] at upper
  have ha : μ A ≠ ⊤ := ((measure_mono hAs).trans_lt measure_closedBall_lt_top).ne
  have hf := (upper.trans_lt (by finiteness)).ne
  refine ⟨hf,?_,?_⟩
  · simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0 ≤ L⁻¹*c by positivity)] using ENNReal.toReal_mono hf lower
  · simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0 ≤ l⁻¹*C by positivity)] using ENNReal.toReal_mono (by finiteness) upper
end P21481
