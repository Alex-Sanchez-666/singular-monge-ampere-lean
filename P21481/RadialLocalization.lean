import P21481.RadialBounds
import P21481.InteriorLocalization
import P21481.ExposedWidth

open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Every nonzero exposed zero of the truncated potential lies on the
truncating sphere, for a truncation inside the comparison neighborhood. -/
theorem localize_radial_zeroes (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u) :
    ∃ R > 0, closedBall (0:E) R ⊆ D ∧
      ∀ e ∈ closedBall (0:E) R, u e = 0 → e ≠ 0 →
      ∀ p, ExposesAt {x ∈ closedBall (0:E) R | u x ≤ 0} e p → e ∈ sphere 0 R := by
  obtain ⟨c,C,b,hc0,hcC,hb,hbD,hm⟩ := hma
  let R := b/2
  have hr : 0 < R := half_pos hb
  have hRb : R < b := half_lt_self hb
  have hD := (closedBall_subset_ball hRb).trans hbD
  refine ⟨R,hr,hD,?_⟩
  intro e he he0 hne p hex
  by_contra hns
  have he' : e ∈ ball (0:E) R :=
    (mem_closedBall.mp he).lt_of_ne fun h => hns (mem_sphere.mpr h)
  obtain ⟨r,m,M,hr0,hm0,hM0,hrad⟩ := radial_local_bounds μ hne
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds he') (closedBall_mem_nhds e hr0))
  have hsR : closedBall e s ⊆ ball (0:E) R := hsub.trans inter_subset_left
  have hsD := hsR.trans ball_subset_closedBall
  have hC := hc0.trans_le hcC
  refine no_exposed_interior μ (hc.subset hD (convex_closedBall _ _))
    (fun z hz => hn z (hD hz)) hs hsD ((hc.continuousOn ho).mono (hsD.trans hD))
    he0 (mem_closedBall_self hr.le) hu (Ne.symm hne)
    (mul_pos hc0 hm0) (mul_pos hC hM0) ?_ (p:=p)
    (fun x hx => hex x ⟨hx.1,hx.2.le⟩)
  intro A hA hAs
  rw [slopeImage_closedBall_restrict hc hD (hAs.trans hsR)]
  obtain ⟨lo,hi⟩ := hm A (hAs.trans (hsR.trans (ball_subset_ball hRb.le))) hA.measurableSet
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
end P21481
