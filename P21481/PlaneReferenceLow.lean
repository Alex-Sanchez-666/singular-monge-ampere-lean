import P21481.PlaneGreenDifference
import P21481.PlaneHighScale
open MeasureTheory Set
namespace P21481

theorem plane_reference_low {T : ℝ → ℝ → ℝ} {c P : ℝ} (hc : 0 < c) (hp : 1 ≤ P)
    (hg : Integrable (planeFluxKernel c P T - planeFluxKernel c 1 T)
      ((volume.restrict (Ioi (0:ℝ))).prod volume))
    (hn : Integrable (planeFluxKernel c P T)
      ((volume.restrict (Ioc 0 (planeSplitHeight P))).prod volume)) :
    Integrable (planeFluxKernel c 1 T) ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
  have hh := (plane_high_scale hc hp (le_refl (planeSplitHeight P))).1
  have h1 := hn.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right hh) le_rfl) le_rfl)
  have h2 := hg.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self) le_rfl) le_rfl)
  simpa only [sub_sub_cancel] using h1.sub h2
end P21481
