import P21481.SlopeCore
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite convex function on an open set has a supporting slope at every point. -/
theorem slopes_nonempty {D : Set E} {u : E → ℝ} (hD : IsOpen D)
    (hc : ConvexOn ℝ D u) {x : E} (hx : x ∈ D) :
    (slopes D u x).Nonempty := by
  let S : Set (E × ℝ) := {p | p.1 ∈ D ∧ u p.1 < p.2}
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hd : ∀ᶠ q : E × ℝ in nhds p, q.1 ∈ D :=
      continuous_fst.continuousAt.preimage_mem_nhds (hD.mem_nhds hp.1)
    have hu : ContinuousAt u p.1 := (hc.continuousOn hD).continuousAt (hD.mem_nhds hp.1)
    exact hd.and ((hu.comp continuous_fst.continuousAt).eventually_lt
      continuous_snd.continuousAt hp.2)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hc.convex_strict_epigraph hS
    (show (x, u x) ∉ S by simp [S])
  let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let b : ℝ := f (0, 1)
  have hsplit (z : E) (t : ℝ) : f (z,t) = g z + t*b := by
    have hp : (z,t) = (z,0) + t • ((0:E),(1:ℝ)) := by ext <;> simp
    rw [hp, map_add, map_smul]
    simp [g, b]
  have hb : 0 < b := by
    have h := hf (x, u x + 1) (show (x, u x+1) ∈ S by exact ⟨hx, by linarith⟩)
    rw [hsplit, hsplit] at h
    nlinarith
  have hbound (z : E) (hz : z ∈ D) : g x + u x*b ≤ g z + u z*b := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    have h := hf (z, u z + ε/b)
      (show (z, u z + ε/b) ∈ S by exact ⟨hz, lt_add_of_pos_right _ (div_pos hε hb)⟩)
    rw [hsplit, hsplit] at h
    have he : (ε/b)*b = ε := div_mul_cancel₀ _ hb.ne'
    nlinarith
  let L : E →L[ℝ] ℝ := (-b⁻¹) • g
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, ?_⟩
  intro z hz
  rw [InnerProductSpace.toDual_symm_apply]
  have hh := hbound z hz
  have hi : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  change u x + (-b⁻¹) * g (z-x) ≤ u z
  rw [map_sub]
  apply (mul_le_mul_iff_right₀ hb).mp
  have he : b * (u x + -b⁻¹ * (g z - g x)) = b*u x - (g z-g x) := by
    field_simp
    ring
  rw [he]
  linarith
end P21481
