import P21481.BodyGainContact
import P21481.GaugeSupportBound
import P21481.GaugeRadialScalar
import P21481.GaugePowerEuler
import P21481.GaugeLevelContact
import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Radial coordinates for a nonzero transported pair at points of differentiability. -/
theorem homogeneous_pair (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {r : ℝ} (hr : 0 < r) {θ y : E} (hy : y ∈ D)
    (ht : 0 < gauge (K:Set E) y) (hx : r • θ ∈ slopes D G y)
    (hs : DifferentiableAt ℝ (fun u => bodyGain K u 0) θ)
    (hf : DifferentiableAt ℝ (gauge (K:Set E)) y) :
    let h := bodyGain K θ 0
    let ρ := gauge (K:Set E) y
    0 < h ∧ y = ρ • gradient (fun u => bodyGain K u 0) θ ∧
    r = (d+1:ℝ) * ρ^d / h ∧ gradient (gauge (K:Set E)) y = h⁻¹ • θ := by
  intro h ρ
  obtain ⟨Y,hY,hyY,hmax⟩ := gauge_level_contact he ht hy (hg y hy) hx
  have hm (z : E) (hz : z ∈ (K:Set E)) : ⟪θ,z⟫ ≤ ⟪θ,Y⟫ := by
    have hh := hmax z hz
    rw [real_inner_smul_left,real_inner_smul_left] at hh
    exact le_of_mul_le_mul_left hh hr
  obtain ⟨hh,hsl⟩ := bodyGain_of_contact K hY hm
  have hu := gauge_power_euler ho hg hy hx
  rw [hg y hy,real_inner_smul_left] at hu
  have hi : ⟪θ,y⟫ = ρ * h := by
    calc
      _ = ⟪θ,ρ • Y⟫ := congrArg (fun z => ⟪θ,z⟫) hyY
      _ = _ := by rw [real_inner_smul_right,← hh]
  rw [hi] at hu
  obtain ⟨hp,hr'⟩ := gauge_radial_scalar hr ht hu
  refine ⟨hp,?_,hr',?_⟩
  · rw [gradient_eq_slope isOpen_univ (mem_univ θ) hs hsl]
    exact hyY
  · exact gauge_contact_gradient ho (fun z hz => interior_subset
      (s := {w : E | ∃ t : ℝ, 0 < t ∧ w ∈ t • (K:Set E)}) (hd ▸ hz))
      (fun z hz => (hm z hz).trans_eq hh.symm) hp hy hyY hh.symm hf

end P21481
