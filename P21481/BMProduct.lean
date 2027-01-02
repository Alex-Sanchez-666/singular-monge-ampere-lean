import P21481.OpenBrunnMinkowski
import Mathlib.Analysis.MeanInequalities
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

theorem bm_product_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    min (∏ i, x i) (∏ i, y i) ≤ ∏ i, (a*x i+b*y i) := by
  let m := min (∏ i, x i) (∏ i, y i)
  have hm : 0 ≤ m := le_min (Finset.prod_nonneg fun i _ => hx i)
    (Finset.prod_nonneg fun i _ => hy i)
  calc
    m = m ^ a * m ^ b := by rw [← Real.rpow_add_of_nonneg hm ha hb,hab,Real.rpow_one]
    _ ≤ (∏ i, x i) ^ a * (∏ i, y i) ^ b :=
      mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) ha)
        (Real.rpow_le_rpow hm (min_le_right _ _) hb) (Real.rpow_nonneg hm _)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hx i) _)
    _ = ∏ i, (x i ^ a * y i ^ b) := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => hx i),
        Real.finsetProd_rpow _ _ (fun i _ => hy i)]
    _ ≤ _ := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _))
      (fun i _ => Real.geom_mean_le_arith_mean2_weighted ha hb (hx i) (hy i) hab)
end P21481
