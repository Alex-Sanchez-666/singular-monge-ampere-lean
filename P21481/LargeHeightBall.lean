import P21481.PackedVolumeLe
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem large_height_ball (μ : Measure E) [μ.IsAddHaarMeasure] {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (hc : ∀ v > 0, Convex ℝ (B v : Set E)) (hi : (interior (B 1 : Set E)).Nonempty)
    {L γ : ℝ} (hL : 0 < L) (hg : 0 ≤ γ)
    (hb : ∀ v : ℝ, 1 ≤ v → μ.real (B v : Set E) ≤ L * v ^ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v → (B v : Set E) ⊆ closedBall 0 (C * v ^ γ) := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let M := μ.real (ball (0:E) (r/2))
  have hp : 0 < M := ENNReal.toReal_pos (measure_ball_pos μ 0 (by positivity : 0 < r/2)).ne'
    measure_ball_lt_top.ne
  refine ⟨L/M * (2*r) + ‖z‖,by positivity,?_⟩
  intro v hv x hx
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hs : (B 1 : Set E) ⊆ (B v : Set E) := hm (by simp) hv' hv
  have h := (packed_volume_le μ (B v).isCompact.measure_lt_top.ne (hc v hv') hr
    (hr'.trans hs) hx).trans (hb v hv)
  have he : ‖x-z‖ ≤ L * v ^ γ / M * (2*r) :=
    (div_le_iff₀ (by positivity : 0 < 2*r)).mp ((le_div_iff₀ hp).mpr h)
  rw [mem_closedBall_zero_iff]
  have hn := mul_le_mul_of_nonneg_left (Real.one_le_rpow hv hg) (norm_nonneg z)
  simp only [div_eq_mul_inv] at he ⊢
  linarith [show ‖x‖ ≤ ‖x-z‖ + ‖z‖ by simpa using norm_add_le (x-z) z]

end P21481
