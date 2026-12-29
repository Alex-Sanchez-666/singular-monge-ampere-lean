import P21481.RankWindow
import P21481.MassRatio
import P21481.Restriction

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

def rankSlopes (n : ℕ) (T : E ≃ₗ[ℝ] E) (A : Set E) : Set E :=
  slopeImage (T ⁻¹' closedBall (0:E) q.R) (fun z => u (T z)/q.t n) A

def blowupSection (n : ℕ) (v : ℝ) : Set E :=
  q.L n ⁻¹' sectionAt (closedBall (0:E) q.R) u (v*q.t n)

theorem rank_comparison (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ A ⊆ ball (0:E) r, MeasurableSet A →
        ENNReal.ofReal c * singularRadialMeasure μ (T '' A) ≤
          ENNReal.ofReal (volumeFactor (q.L n)) * μ (rankSlopes q n T A) ∧
        ENNReal.ofReal (volumeFactor (q.L n)) * μ (rankSlopes q n T A) ≤
          ENNReal.ofReal C * singularRadialMeasure μ (T '' A) := by
  obtain ⟨c,C,R,hc,hC,hR,_,H⟩ := hma
  refine ⟨c,C,hc,hc.trans_le hC,?_⟩
  intro r hr
  filter_upwards [rank_window q hr hR] with n hn
  intro T hp A ha hm
  have h := H (T '' A) ((image_mono ha).trans (hn T hp))
    (T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm)
  rw [slope_volume_transform μ T (q.L n) (q.heights n).1 hp] at h
  exact h
end P21481
