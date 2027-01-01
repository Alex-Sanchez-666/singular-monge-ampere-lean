import P21481.PlaneSlopePair
open Filter Topology
namespace P21481

theorem plane_coordinates_unique {U X Y : ℝ × ℝ → ℝ} {T S : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) (k : PlaneCoordinates U X Y S) : T = S := by
  have cmp {A B : ℝ → ℝ → ℝ} (ha : PlaneCoordinates U X Y A)
      (hb : PlaneCoordinates U X Y B) (p y : ℝ) : A p y ≤ B p y := by
    have hc : Continuous (fun q => B q y) :=
      hb.continuous.comp (continuous_id'.prodMk continuous_const)
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi p) (x := p))
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h1 := ha.support (A p y) y (B q y) y
    have h2 := hb.support (B q y) y (A p y) y
    rw [ha.inverse] at h1
    rw [hb.inverse] at h2
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (show p < q from hq))
    linarith only [h1,h2]
  funext p y
  exact le_antisymm (cmp h k p y) (cmp k h p y)
end P21481
