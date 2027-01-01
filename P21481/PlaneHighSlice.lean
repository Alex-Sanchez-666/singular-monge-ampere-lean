import P21481.PlaneHighWeight
import P21481.PlaneFluxSliceRemainder
import P21481.PlanePhiJoint1
import P21481.PlanePhiLargeDecay
import P21481.PlanePhiSmallDecay
open MeasureTheory
namespace P21481

theorem plane_high_slice {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c K P y : ℝ} (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ L p v : ℝ, 1 ≤ L → Real.sqrt (4*c*|v|) ≤ L →
      |T p v| ≤ K*(L+|p|)^((9:ℝ)/8))
    (hp : 1 ≤ P) (hy : 0 < y) :
    let L := max P (Real.sqrt (4*c*y))
    let f := fun p => deriv (fun x => planePhi c P x y) p*(planeNearFlux T y p-T p 0/y)
    Integrable f ∧ (∫ p, |f p|) ≤
      19488*(K^((3:ℝ)/2)*L^((27:ℝ)/16)/y^((3:ℝ)/2))/L := by
  intro L f
  have hp' := zero_lt_one.trans_le hp
  have hl : 1 ≤ L := hp.trans (le_max_left _ _)
  have hl' := zero_lt_one.trans_le hl
  let k := fun p => deriv (fun x => planePhi c P x y) p
  have hcont : Continuous k := continuous_iff_continuousAt.mpr fun p =>
    (plane_phi_joint1 hc hy hp' p).comp (continuousAt_const.prodMk continuousAt_id)
  apply plane_flux_slice_remainder h hl' (by positivity) hcont
  · intro p
    unfold L k
    rcases le_total (Real.sqrt (4*c*y)) P with hs|hs
    · rw [max_eq_left hs]
      exact plane_phi_small_decay hc hy hp' hs p
    rw [max_eq_right hs]
    exact plane_phi_large_decay hc hy hp' hs (Real.sq_sqrt (by positivity)) p
  intro p v hv
  apply plane_high_weight hk hl' hy
  apply ht L p v hl
  rw [hv,abs_of_pos hy]
  exact le_max_right _ _
end P21481
