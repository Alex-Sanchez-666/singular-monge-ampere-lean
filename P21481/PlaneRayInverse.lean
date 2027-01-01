import P21481.PlaneAxisProfile
open Filter Topology
namespace P21481

theorem plane_ray_inverse {g X q : ℝ → ℝ} (hs : ∀ x y, g x + X x*(y-x) ≤ g y)
    (hi : ∀ p, X (q p) = p) :
    Tendsto q atTop atTop ∧ (∀ x p, p < X x → q p ≤ x) := by
  have hm : Monotone X := by
    intro x y h
    rcases h.eq_or_lt with rfl|hl
    · exact le_rfl
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hl)).mp
    linarith only [hs x y,hs y x]
  constructor
  · apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_gt_atTop (X b)] with p hp
    by_contra! h
    exact hp.not_ge ((hi p).symm.le.trans (hm h.le))
  intro x p hp
  by_contra! h
  exact hp.not_ge ((hm h.le).trans (hi p).le)
end P21481
