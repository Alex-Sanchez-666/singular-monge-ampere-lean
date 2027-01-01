import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_shift_ftc (h : PlaneCoordinates U X Y T) {L : ℝ} (hl : 0 ≤ L) (s e : ℝ) :
    (∫ p in Icc (-L) L, (T (p+s) 0 - T (p-s) 0 + e)) =
      (planeLegendre U T (L+s) 0 - planeLegendre U T (L-s) 0 + e*L) -
      (planeLegendre U T (-L+s) 0 - planeLegendre U T (-L-s) 0 + e*(-L)) := by
  let f := fun p => planeLegendre U T (p+s) 0 - planeLegendre U T (p-s) 0 + e*p
  apply plane_segment_ftc (f:=f) (neg_le_self hl)
  · intro p _
    have h1 := (plane_legendre_dp h (p+s) 0).comp p ((hasDerivAt_id' p).add_const s)
    have h2 := (plane_legendre_dp h (p-s) 0).comp p ((hasDerivAt_id' p).sub_const s)
    simpa only [mul_one, Function.comp_def, Pi.sub_def, Pi.add_def, f] using
      ((h1.sub h2).add ((hasDerivAt_id' p).const_mul e))
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  exact (((ht.comp (continuous_id'.add continuous_const)).sub
    (ht.comp (continuous_id'.sub continuous_const))).add continuous_const).continuousOn.integrableOn_compact isCompact_Icc

end
end P21481
