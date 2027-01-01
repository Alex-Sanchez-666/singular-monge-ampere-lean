import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem split_slope_image (V : Submodule ℝ E) (G : V → ℝ) (B : Vᗮ → ℝ)
    (H : E → ℝ) (he : ∀ (x : V) (z : Vᗮ), H ((x:E)+(z:E)) = G x + B z)
    (A : Set V) :
    slopeImage univ H (V.subtype '' A) =
      {p : E | V.orthogonalProjectionOnto p ∈ slopeImage univ G A ∧
        Vᗮ.orthogonalProjectionOnto p ∈ slopes univ B 0} := by
  have hx (x : V) : H x = G x + B 0 := by simpa using he x 0
  ext p
  constructor
  · rintro ⟨_,⟨x,hx',rfl⟩,hp⟩
    change p ∈ slopes univ H (x:E) at hp
    refine ⟨⟨x,hx',?_⟩,?_⟩
    · intro y _
      have h := hp y (mem_univ _)
      rw [hx,hx] at h
      rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
      change G x + ⟪p,(y:E)-(x:E)⟫ ≤ _
      linarith
    intro z _
    have h := hp ((x:E)+(z:E)) (mem_univ _)
    rw [hx,he,add_sub_cancel_left] at h
    rw [sub_zero,Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
    linarith
  rintro ⟨⟨x,hx',hp⟩,hq⟩
  refine ⟨x,⟨x,hx',rfl⟩,?_⟩
  intro y _
  let a := V.orthogonalProjectionOnto y
  let b := Vᗮ.orthogonalProjectionOnto y
  have hy : (a:E)+(b:E) = y := by
    change V.starProjection y + Vᗮ.starProjection y = y
    rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
  have h := hp a (mem_univ _)
  have h' := hq b (mem_univ _)
  rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  rw [sub_zero,Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right] at h'
  change G x + ⟪p,(a:E)-(x:E)⟫ ≤ G a at h
  rw [hx,← hy,he,show (a:E)+(b:E)-(x:E) = (a:E)-(x:E)+(b:E) by abel,inner_add_right]
  linarith

end P21481
