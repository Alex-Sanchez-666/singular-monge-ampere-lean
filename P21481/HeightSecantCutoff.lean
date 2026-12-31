import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic

open Set
namespace P21481

/-- A strict comparison of two heights rules out all maximizing heights
on the far side, including a possible plateau at the smaller value. -/
theorem height_secant_cutoff {G : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) G)
    {a v w : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hw : v < w)
    (hm : ∀ t, 0 ≤ t → G t ≤ G a) :
    (G v < G w → v < a) ∧ (G w < G v → a < w) := by
  constructor
  · intro h
    rcases lt_trichotomy a v with h₁|rfl|h₁
    · have hs := hc.slope_anti_adjacent ha (hv.trans hw.le) h₁ hw
      exact ((div_pos (sub_pos.mpr h) (sub_pos.mpr hw)).not_ge
        (hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm v hv))
          (sub_nonneg.mpr h₁.le)))).elim
    · exact (h.not_ge (hm w (hv.trans hw.le))).elim
    exact h₁
  · intro h
    rcases lt_trichotomy a w with h₁|rfl|h₁
    · exact h₁
    · exact (h.not_ge (hm v hv)).elim
    have hs := hc.slope_anti_adjacent hv ha hw h₁
    exact ((div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hw)).not_ge
      ((div_nonneg (sub_nonneg.mpr (hm w (hv.trans hw.le))) (sub_nonneg.mpr h₁.le)).trans hs)).elim

end P21481
