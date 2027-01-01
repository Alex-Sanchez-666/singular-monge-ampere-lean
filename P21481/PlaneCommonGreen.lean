import P21481.PlaneCoordinatesUnique
import P21481.PlaneGreenDifference
import P21481.PlaneChartGreen
open MeasureTheory Set
namespace P21481

theorem plane_common_green {U X Y : ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ P : ℝ, 1 < P → PlaneGreenIdentity U X Y c P) :
    ∃ T, PlaneCoordinates U X Y T ∧ ∀ P : ℝ, 1 < P →
      let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)
      let g := planeFluxKernel c P T - planeFluxKernel c 1 T
      Integrable g μ ∧ (∫ z, g z ∂μ) = 0 := by
  obtain ⟨T,ht,_⟩ := hg 2 (by norm_num)
  refine ⟨T,ht,?_⟩
  intro P hp
  obtain ⟨S,hs,_,hi,he⟩ := hg P hp
  rw [plane_coordinates_unique ht hs]
  exact plane_green_difference hs hc hp hi he
end P21481
