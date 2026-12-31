import P21481.ClipCenter
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem soft_center_subsequence (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c) (hc' : c ≠ ∞)
    (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    {b : ℝ} (hb : 1 < b) (hbd : b < d)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) (ht : Tendsto η atTop (𝓝[>] 0))
    {A C : ℝ≥0∞} (hC : C ≠ ∞) {R : ℝ} (hr : 0 ≤ R) :
    let g := gauge (K:Set E)
    let W := fun y => ENNReal.ofReal (Real.exp (-(g y^b)))
    (∀ n, ∀ y ∈ D, ‖(g y + η n)⁻¹ • y‖ ≤ R) →
    (∀ n, ∃ a : E, (∫⁻ y, W y * ENNReal.ofReal (‖(g y + η n)⁻¹ • y - a‖^2) ∂μ.withDensity w) ≤
      A + C * ∫⁻ y, ENNReal.ofReal (Real.exp (-(g y^b)) * softRadialError b (η n) (g y))
        ∂μ.withDensity w) →
    ∃ p ∈ closedBall (0:E) (2*R),
      (∫⁻ y, W y * ENNReal.ofReal (‖(g y)⁻¹ • y - p‖^2) ∂μ.withDensity w) ≤ A := by
  intro g W hR hl
  choose a ha using hl
  obtain ⟨p,hp',φ,hφ,hlim⟩ := (isCompact_closedBall (0:E) (2*R)).tendsto_subseq
    (fun n => clipCenter_mem hr (a n))
  refine ⟨p,hp',soft_position_limit μ K ho hc hw hm hd hg he hn hp hc' hf hb hbd
    (η := η ∘ φ) (fun n => hη (φ n)) (ht.comp hφ.tendsto_atTop) hlim hC ?_⟩
  intro n
  refine le_trans ?_ (ha (φ n))
  apply lintegral_mono_ae
  filter_upwards [transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y hy
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (clipCenter_le (hR (φ n) y hy.1) (a (φ n)))) bot_le

end P21481
