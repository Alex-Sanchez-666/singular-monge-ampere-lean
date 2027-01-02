import P21481.SectionDepthContacts
import P21481.SectionSlopeDepth
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_small_mass (ha : 0 < a) (hr : 0 < r) :
    ∃ L > (0:ℝ), μ (ball (0:E) L) < ENNReal.ofReal a * μ (ball (0:E) r) := by
  let B := ENNReal.ofReal a * μ (ball (0:E) r)
  have hb : 0 < B.toReal := ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.ofReal_pos.mpr ha).ne' (measure_ball_pos μ _ hr).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)
  let n := Module.finrank ℝ E
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  let V := μ.real (ball (0:E) 1)
  have h : Continuous (fun t : ℝ => t^n * V) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t^n * V < B.toReal :=
    (h.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (gt_mem_nhds (by simpa [zero_pow hn] using hb))
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he).exists
  have hp : 0 < L := hL
  refine ⟨L,hp,?_⟩
  by_contra! hh
  have ht := ENNReal.toReal_mono measure_ball_ne_top hh
  change B.toReal ≤ (μ (ball (0:E) L)).toReal at ht
  conv_rhs at ht => rw [μ.addHaar_ball_of_pos _ hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact hl.not_ge ht
end P21481
