import P21481.TailPacking
import P21481.ScaleMeasure
open scoped Pointwise
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem tail_small (hd : Module.finrank ℝ E = d) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      singularRadialMeasure μ (T '' shortTail (q.p n).v q.k b) ≤
      ENNReal.ofReal ε * singularRadialMeasure μ (T '' ball (0:E) 1) := by
  let c := (2:ℝ)^(1-(d:ℝ))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (ε*c))
  have h1 : 1 ≤ ENNReal.ofReal ε * ((N:ℝ≥0∞) * ENNReal.ofReal c) := by
    have hh : 1 ≤ ε*((N:ℝ)*c) := by
      rw [mul_left_comm]
      exact ((div_lt_iff₀ (mul_pos he hc)).mp hN).le
    have h := ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_one,ENNReal.ofReal_mul he.le,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast] at h
  filter_upwards [tail_packing μ q hd (lt_min hb zero_lt_one) (min_le_right b 1) N] with n H
  intro T hp
  have hs : shortTail (q.p n).v q.k b ⊆ shortTail (q.p n).v q.k (min b 1) := by
    rintro x ⟨hx,i,hi,hh⟩
    exact ⟨hx,i,hi,(min_le_left _ _).trans_lt hh⟩
  apply (measure_mono (image_mono (f:=T) hs)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (H T hp) (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal ε))
  rw [← mul_assoc (N:ℝ≥0∞),← mul_assoc]
  exact le_mul_of_one_le_left bot_le h1
end P21481
