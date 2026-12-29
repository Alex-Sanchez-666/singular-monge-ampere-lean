import Mathlib.Analysis.Convex.Gauge
import P21481.LineJet
import Mathlib.Tactic.Linarith
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

noncomputable def gaugeSq (W : Set E) (x : E) : ℝ := (gauge W x)^2

noncomputable def radialPoint (W : Set E) (x : E) := (gauge W x)⁻¹ • x

theorem gaugeSq_sublevel (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (z : E) :
    z ∈ W ↔ gaugeSq W z < 1 := by
  have hi : gauge W z < 1 ↔ z ∈ W := by
    rw [gauge_lt_one_iff_mem_interior hc (ho.mem_nhds h0),ho.interior_eq]
  rw [← hi]
  have h := gauge_nonneg (s:=W) z
  unfold gaugeSq
  constructor <;> intro h' <;> nlinarith

theorem gaugeSq_scale (W : Set E) (x : E) (r : ℝ) (hr : 0 < r) :
    gaugeSq W (r • x) = r^2*gaugeSq W x := by
  simp only [gaugeSq,gauge_smul_of_nonneg hr.le,smul_eq_mul,mul_pow]

theorem radialPoint_frontier (hc : Convex ℝ W) (h0 : W ∈ 𝓝 0)
    (hx : 0 < gauge W x) : radialPoint W x ∈ frontier W := by
  rw [← gauge_eq_one_iff_mem_frontier hc h0,radialPoint,
    gauge_smul_of_nonneg (inv_nonneg.mpr hx.le),smul_eq_mul,inv_mul_cancel₀ hx.ne']
end P21481
