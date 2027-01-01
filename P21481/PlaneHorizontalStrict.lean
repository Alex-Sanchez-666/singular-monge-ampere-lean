import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_horizontal_strictMono
    (hs : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hm : ∀ x t y : ℝ, x<t → 2*U ((x+t)/2,y) < U (x,y)+U (t,y))
    (y : ℝ) : StrictMono (fun x => X (x,y)) := by
  intro x t h
  change X (x,y) < X (t,y)
  by_contra! hn
  linarith only [hs x y ((x+t)/2) y,hs t y ((x+t)/2) y,hm x t y h,
    mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr h.le)]

end
end P21481
