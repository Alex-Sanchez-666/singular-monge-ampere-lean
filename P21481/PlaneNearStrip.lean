import P21481.PlaneNearIntegrable
import P21481.PlaneNearL1
import P21481.PlaneNearJoint
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_near_strip (h : PlaneCoordinates U X Y T) {L : ℝ} (hl : 0 < L) :
    Integrable (Function.uncurry (planeNearFlux T))
      ((volume.restrict (Ioc 0 (L^2))).prod (volume.restrict (Icc (-L) L))) := by
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  obtain ⟨N,hn⟩ := (isCompact_Icc (a:=-(2*L)) (b:=2*L)).exists_bound_of_continuousOn ht.continuousOn
  have hv : Continuous (fun z : ℝ × ℝ => Y (T z.1 z.2,z.2)) :=
    h.vertical.comp (h.continuous.prodMk continuous_snd)
  obtain ⟨M,hm⟩ := ((isCompact_Icc (a:=-(2*L)) (b:=2*L)).prod
    (isCompact_Icc (a:=-(L^2)) (b:=L^2))).exists_bound_of_continuousOn hv.continuousOn
  apply plane_near_integrable (C:=8*(N+L*M)+6*L*Real.sqrt N) (sq_nonneg L) (plane_near_joint h)
  intro y hy
  have hs := Real.sqrt_pos.mpr hy.1
  have hsl : Real.sqrt y ≤ L := (Real.sqrt_le_iff).mpr ⟨hl.le,hy.2⟩
  have h1 (p : ℝ) (hp : |p| ≤ 2*L) : |T p 0| ≤ N := by
    simpa only [Real.norm_eq_abs] using hn p (abs_le.mp hp)
  have h2 (p t : ℝ) (hp : |p| ≤ 2*L) (ht' : |t| ≤ (Real.sqrt y)^2) :
      |Y (T p t,t)| ≤ M := by
    rw [Real.sq_sqrt hy.1.le] at ht'
    simpa only [Real.norm_eq_abs] using hm (p,t) ⟨abs_le.mp hp,abs_le.mp (ht'.trans hy.2)⟩
  have hb := (plane_near_L1 h hs hsl h1 h2).2
  rw [Real.sq_sqrt hy.1.le] at hb
  exact hb

end
end P21481
