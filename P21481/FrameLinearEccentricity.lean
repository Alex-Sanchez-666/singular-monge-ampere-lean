import P21481.SplitVolumeLower
import P21481.DiameterContinuity
import P21481.LateFamilyNonempty
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E]

theorem frame_linear_eccentricity {f : E → ℝ}
    (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) {c : ℝ} (h : 0 < c)
    (hd : 0 < diam (sectionAt univ f 1)) :
    ∃ B > (0:ℝ), ∀ t ≥ (1:ℝ), ∀ i, c * diam (sectionAt univ f t) ≤ B*t*(p t).l i := by
  let M := 2*(Module.finrank ℝ E:ℝ)
  have hM : 0 < M := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold M
    positivity
  let j : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩
  have hj := (p 1).pos j
  refine ⟨c * diam (sectionAt univ f 1) * M / (p 1).l j,by positivity,?_⟩
  intro t ht i
  have ht' := zero_lt_one.trans_le ht
  have hcomp (s : ℝ) (hs : 0 < s) := sectionAt_isCompact (u:=f) one_pos hs.le
    (subset_univ _) ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hdiam := section_diam_scale (fun x _ => hn x) hcomp one_pos ht
  rw [div_one] at hdiam
  have hi : (p 1).l j ≤ M*(p t).l i := ((p 1).order (show i ≤ j by
    change i.val ≤ d-1
    omega)).trans (nested_axes (p 1) (p t) hM.le (hf 1 one_pos).1 (sectionAt_mono ht)
      (hf t ht').2 i)
  refine (mul_le_mul_of_nonneg_left hdiam h.le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hj]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ c*(t*diam (sectionAt univ f 1)))).trans_eq
    (by ring)

end P21481
