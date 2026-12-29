import P21481.WeightedSmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481

/-- Substitution t = (1-q)^(1/l) removes the singularity at q = 1. -/
noncomputable def edgeTail (l : ℕ) (b t : ℝ) :=
  ∫ s : ℝ in 0..t, s^(l-2)*((l:ℝ)/2*(1-s^l)^(b-1))

theorem edgeTail_data {l : ℕ} (hl : 2 ≤ l) (b : ℝ) :
    ContDiffOn ℝ ∞ (edgeTail l b) (Ioo (-1) 1) ∧
    ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt (edgeTail l b)
      (t^(l-2)*((l:ℝ)/2*(1-t^l)^(b-1))) t := by
  let S := Ioo (-1:ℝ) 1
  let g := fun s : ℝ => (l:ℝ)/2*(1-s^l)^(b-1)
  have hs : (0:ℝ) ∈ S := ⟨by norm_num,by norm_num⟩
  have hg : ContDiffOn ℝ ∞ g S := by
    intro s h
    have hu : 0 < 1-s^l := by
      have ha : |s| < 1 := abs_lt.mpr h
      exact sub_pos.mpr ((le_abs_self _).trans_lt (by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg s) ha (by omega)))
    exact (contDiffAt_const.mul ((contDiffAt_const.sub
      (contDiffAt_id.pow l)).rpow_const_of_ne hu.ne')).contDiffWithinAt
  constructor
  · have he : edgeTail l b = fun t : ℝ => t^(l-1)*angularIntegral (l-1) g t := by
      funext t
      simpa [edgeTail,g,show l-1-1 = l-2 by omega] using (angularIntegral_rescale (a:=l-1) (by omega) g 1 t).symm
    rw [he]
    exact (contDiffOn_id.pow _).mul
      (angularIntegral_smooth (l-1) isOpen_Ioo (convex_Ioo _ _) hs hg)
  intro t ht
  have hh : ContinuousOn (fun s : ℝ => s^(l-2)*g s) S :=
    (continuousOn_id.pow _).mul hg.continuousOn
  have hsub := (convex_Ioo (-1:ℝ) 1).ordConnected.uIcc_subset hs ht
  exact intervalIntegral.integral_hasDerivAt_right ((hh.mono hsub).intervalIntegrable)
    (hh.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hh.continuousAt (isOpen_Ioo.mem_nhds ht))
end P21481
