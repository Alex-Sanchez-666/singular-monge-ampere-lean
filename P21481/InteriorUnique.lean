import P21481.InteriorRanks
import P21481.CompactContact
import P21481.RadiusComparison
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem rank_local_bounds (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {e : E} (he : e ∈ ball (0:E) 1) (hne : e ≠ 0) :
    ∃ R c C : ℝ, 0 < R ∧ 0 < c ∧ 0 < C ∧ closedBall e R ⊆ ball (0:E) 1 ∧
      ∀ A : Set E, IsOpen A → A ⊆ closedBall e R →
        μ (slopeImage (ball 0 1) u A) ≠ ⊤ ∧
        c * μ.real A ≤ μ.real (slopeImage (ball 0 1) u A) ∧
        μ.real (slopeImage (ball 0 1) u A) ≤ C * μ.real A := by
  obtain ⟨b,heb,hb1⟩ := exists_between (show ‖e‖ < 1 by simpa using he)
  obtain ⟨c,C,hc0,hcC,hm⟩ := convex_comparison_radius hc (gradient_measurable u)
    (gradient_selection μ hc) hlaw hX hfull hb b ((norm_nonneg _).trans_lt heb) hb1
  have he' : e ∈ ball (0:E) b := by simpa using heb
  obtain ⟨r,m,M,hr0,hm0,hM0,hrad⟩ := radial_local_bounds μ hne
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds he') (closedBall_mem_nhds e hr0))
  have hsR : closedBall e s ⊆ ball (0:E) b := hsub.trans inter_subset_left
  have hC := hc0.trans_le hcC
  refine ⟨s,c*m,C*M,hs,mul_pos hc0 hm0,mul_pos hC hM0,hsR.trans (ball_subset_ball hb1.le),?_⟩
  intro A hA hAs
  obtain ⟨lo,hi⟩ := hm A (hAs.trans hsR) hA.measurableSet
  obtain ⟨l,h⟩ := hrad A hA.measurableSet (hAs.trans (hsub.trans inter_subset_right))
  have lower := (mul_le_mul_of_nonneg_left l (show 0 ≤ ENNReal.ofReal c from bot_le)).trans lo
  have upper := hi.trans (mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal C from bot_le))
  have ha : μ A ≠ ⊤ := ((measure_mono hAs).trans_lt measure_closedBall_lt_top).ne
  have hf := (upper.trans_lt (by finiteness)).ne
  refine ⟨hf,?_,?_⟩
  · have hh := ENNReal.toReal_mono hf lower
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le,
      ENNReal.toReal_ofReal hm0.le,measureReal_def,mul_assoc] using hh
  · have hh := ENNReal.toReal_mono (by finiteness) upper
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal hM0.le,measureReal_def,mul_assoc] using hh

theorem unique_interior_rank (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {y : E} (hy : y ∈ X) :
    ∃ x ∈ ball (0:E) 1, slopes univ (dualBall u) y = {x} := by
  have h := interior_ranks hc hlaw ho hX hb hy
  have heq : slopes univ (dualBall u) y = {x ∈ ball (0:E) 1 | y ∈ slopes (ball 0 1) u x} := by
    ext x
    exact ⟨fun hx => ⟨h hx,(dual_pair_iff hc (h hx)).mp hx⟩,
      fun hx => (dual_pair_iff hc hx.1).mpr hx.2⟩
  have hs := compact_contact_unique μ isOpen_ball hc (dual_rank_compact hc y) heq
    (fun _ hx => rank_local_bounds hc hlaw hX hfull hb (h hx))
  obtain ⟨x,hx⟩ := slopes_nonempty isOpen_univ (dual_convex hc) (mem_univ y)
  exact ⟨x,h hx,hs.eq_singleton_of_mem hx⟩
end P21481
