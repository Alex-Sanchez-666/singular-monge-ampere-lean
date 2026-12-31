import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481

open Topology

theorem gauge_variance_limit {d : ℕ} {V A : ℝ} (hd : 1 < d)
    (hl : ∀ b : ℝ, 1 < b → b < d → ((d:ℝ)-b) * V ≤ A) :
    ((d:ℝ)-1) * V ≤ A := by
  have ht : Continuous (fun b : ℝ => ((d:ℝ)-b) * V) := by fun_prop
  apply le_of_tendsto (ht.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (1:ℝ) < d by exact_mod_cast hd))] with b hb hu
  exact hl b hb hu

end P21481
