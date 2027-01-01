import P21481.ChartConjugateLimit
import P21481.RoundGainPower
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem round_chart_trace (V : Submodule ℝ E) {k : ℕ} (hk : 0 < k)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hr : ∀ v, (X v : Set E) = V.subtype '' closedBall 0 ((1/2)*v.val^((k:ℝ)+1)⁻¹))
    {t b : ℕ → ℝ} (hp : ∀ n, PhysicalChart f (t n) (A n))
    (hA : Tendsto A atTop (𝓝 X)) (hb : ∀ n, 0 < b n)
    {D : ℝ} (hd : Tendsto (fun n => diam (sectionAt univ f (t n))*b n/t n) atTop (𝓝 D))
    {H : E → ℝ} (hu : ∀ x ∈ V, Tendsto (fun n => f (b n • x)/t n) atTop (𝓝 (H x)))
    (hpos : ∃ x ∈ V, 0 < H x) :
    ∃ c > (0:ℝ), ∀ x ∈ V, H x = c * ‖x‖^(1+1/(k:ℝ)) := by
  obtain ⟨c,_,hc'⟩ := round_gain_power hk D
  have h (x) (hx : x ∈ V) : H x = c * ‖x‖^(1+1/(k:ℝ)) := by
    have h2 := (hu _ (V.smul_mem (2:ℝ) hx)).bddAbove_range
    have he := chart_conjugate_limit hc hn hz hp hA hb hd (hu x hx) h2
    have hg (v : Ioi (0:ℝ)) : bodyGain (X v) x 0 =
        (1/2)*v.val^((k:ℝ)+1)⁻¹ * ‖x‖ :=
      plane_ball_gain V (by have hv : 0 < v.val := v.property; positivity) (hr v) hx
    simp_rw [hg] at he
    exact hc' _ _ (norm_nonneg _) (ge_of_tendsto' (hu x hx)
      (fun i => div_nonneg (hn _) (hp i).1.le)) he
  refine ⟨c,?_,h⟩
  obtain ⟨x,hx,hp'⟩ := hpos
  rw [h x hx] at hp'
  exact pos_of_mul_pos_left hp' (by positivity)

end P21481
