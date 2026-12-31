import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem polar_secant_bound {H : ℝ → ℝ} {v t : ℝ} (hv : 0 < v) (ht : v < t)
    (hp : 0 < H v) (hm : H v ≤ H t) (hs : v * H t ≤ t * H v) :
    ‖slope (fun w => w / H w) v t‖ ≤ (v / H v) / v := by
  have hp' := hp.trans_le hm
  have h1 := (div_le_div_iff₀ hp hp').mpr hs
  have h2 := div_le_div_of_nonneg_left (hv.trans ht).le hp hm
  rw [slope_def_field,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht.le)),div_le_iff₀ (sub_pos.mpr ht)]
  calc
    _ ≤ t / H v - v / H v := sub_le_sub h2 le_rfl
    _ = _ := by field_simp

end P21481
