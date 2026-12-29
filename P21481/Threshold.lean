import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A threshold lower bound for the dyadic convex-gap integral. -/
namespace P21481
open Set MeasureTheory
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]

/-- If at most half the mass lies below t, a nonnegative integrable function
has integral at least t times half the total mass. -/
theorem threshold_integral (ν : Measure E) {B : Set E} {g : E → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hm : MeasurableSet B)
    (hv : ν B = ENNReal.ofReal r) (hg : IntegrableOn g B ν)
    (hn : ∀ x ∈ B, 0 ≤ g x)
    (hs : MeasurableSet {x | x ∈ B ∧ g x ≤ t})
    (hl : ν.real {x | x ∈ B ∧ g x ≤ t} ≤ r / 2) :
    t * (r / 2) ≤ ∫ x in B, g x ∂ν := by
  let L := {x | x ∈ B ∧ g x ≤ t}
  let H := B \ L
  have hfinite : ν B ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have hHm : MeasurableSet H := hm.diff hs
  have hHsub : H ⊆ B := sdiff_subset
  have hHmass : r / 2 ≤ ν.real H := by
    change r / 2 ≤ ν.real (B \ L)
    rw [measureReal_sdiff (show L ⊆ B from fun _ h => h.1) hs hfinite]
    have hreal : ν.real B = r := by
      rw [measureReal_def, hv, ENNReal.toReal_ofReal hr.le]
    rw [hreal]
    linarith
  have hconst : IntegrableOn (fun _ : E => t) B ν := integrableOn_const hfinite
  have hcompare :
      ∫ x in B, H.indicator (fun _ => t) x ∂ν ≤ ∫ x in B, g x ∂ν := by
    apply setIntegral_mono_on (hconst.indicator hHm) hg hm
    intro x hx
    by_cases hxH : x ∈ H
    · rw [indicator_of_mem hxH]
      have hgt : t < g x := lt_of_not_ge (fun hle => hxH.2 ⟨hx, hle⟩)
      exact hgt.le
    · rw [indicator_of_notMem hxH]
      exact hn x hx
  calc
    t * (r / 2) ≤ t * ν.real H := mul_le_mul_of_nonneg_left hHmass ht.le
    _ = ∫ x in B, H.indicator (fun _ => t) x ∂ν := by
      rw [setIntegral_indicator hHm, inter_eq_right.mpr hHsub,
        setIntegral_const, smul_eq_mul]
      ring
    _ ≤ ∫ x in B, g x ∂ν := hcompare

end P21481
