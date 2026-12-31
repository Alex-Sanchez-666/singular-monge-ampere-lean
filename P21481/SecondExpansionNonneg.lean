import P21481.SecondExpansionSlopes
import P21481.InverseSlopeExpansions
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

theorem SecondExpansion.nonneg {D : Set E} {f : E → ℝ} {x p : E}
    {A : E →L[ℝ] E} (h : SecondExpansion f x p A) (ho : IsOpen D)
    (hx : x ∈ D) (hp : p ∈ P21481.slopes D f x) (v : E) :
    0 ≤ ⟪A v,v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  by_contra! hn
  let ε := -⟪A v,v⟫ / (4*‖v‖^2)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hd : ∀ᶠ u in 𝓝 (0:E), x+u ∈ D :=
    (show Continuous (fun u => x+u) by fun_prop).continuousAt.eventually
      (ho.mem_nhds (by simpa using hx))
  obtain ⟨t,ht0,hu,hD⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually ((h.2 ε he).and hd))).exists
  have ht' := mem_Ioi.mp ht0
  have hlo := hp _ hD
  rw [add_sub_cancel_left] at hlo
  have hu' := (abs_le.mp hu).2
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg ht'.le] at hu'
  have hmul : ε * (t * ‖v‖)^2 = -⟪A v,v⟫ * t^2 / 4 := by
    unfold ε
    field_simp
  rw [hmul] at hu'
  rw [real_inner_smul_right] at hu' hlo
  linarith only [hu',hlo,mul_neg_of_neg_of_pos hn (sq_pos_of_pos ht')]

end P21481
