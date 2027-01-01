import P21481.PlaneTestLocal
import P21481.PlaneSideBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeSide_limit {c P a b D : ℝ} (hc : 0 < c) (hp : 1 < P) (ha : 0 < a)
    {B Q : ℝ → ℝ → ℝ}
    (hb : ∀ y ∈ Icc a b, ∀ p, |B p y / y| ≤ D*(1+|p|)^2)
    (hq : ∀ y ∈ Icc a b, ∀ p, |Q y p| ≤ D*(1+|p|)^2) :
    Tendsto (fun R : ℝ => ∫ y in Icc a b, planeSide c P B Q y R -
      planeSide c P B Q y (-R)) atTop (𝓝 0) := by
  let M := max P (Real.sqrt (4*c*b))
  refine planeSide_vanish (C:=2*c*(9744*M^2)*D) ?_
  intro y hy p
  have hs : Real.sqrt (4*c*y) ≤ M := (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ 4*c))).trans (le_max_right _ _)
  have hy' := ha.trans_le hy.1
  obtain ⟨h1,h2⟩ := planeTest_local hc hp hy' (le_max_left _ _) hs p
  exact planeSide_bound hc (by positivity)
    ((le_add_of_nonneg_right (mul_nonneg hy'.le (abs_nonneg _))).trans h1)
    h2 (hb y hy p) (hq y hy p)

end
end P21481
