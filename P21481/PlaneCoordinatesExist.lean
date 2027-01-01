import P21481.PlaneHorizontalSurjective
import P21481.PlaneInverseContinuous
import P21481.PlaneHorizontalStrict
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

/-- The maximizer exists uniquely on every horizontal line, including the singular axis. -/
theorem plane_coordinates_exist {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hs : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hm : ∀ x t y : ℝ, x<t → 2*U ((x+t)/2,y) < U (x,y)+U (t,y))
    (hx : Continuous X) (hy : Continuous Y) : ∃! T, PlaneCoordinates U X Y T := by
  choose T hi using plane_horizontal_surjective ha hl hs hx
  have hmono := plane_horizontal_strictMono hs hm
  refine ⟨T, ⟨hs, hy, hi, plane_inverse_continuous hx hmono hi⟩, ?_⟩
  intro S hS
  funext p y
  exact (hmono y).injective ((hS.inverse p y).trans (hi p y).symm)

end
end P21481
