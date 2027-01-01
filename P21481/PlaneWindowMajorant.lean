import P21481.PlaneWindowIntegral
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_window_majorant (h : PlaneCoordinates U X Y T)
    {s L M N A B : ℝ} (hs : 0 ≤ s) (hsl : s ≤ L)
    (hn : ∀ p : ℝ, |p| ≤ 2*L → |T p 0| ≤ N)
    (ha : 0 ≤ A) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ p : ℝ, |p| ≤ L → |f p| ≤ A * planeWindow T s M p + B) :
    (∫ p in Icc (-L) L, |f p|) ≤ A*(4*s*(N+L*M)) + 2*L*B := by
  have hl := hs.trans hsl
  have hi : IntegrableOn (fun p => A * planeWindow T s M p) (Icc (-L) L) :=
    (continuous_const.mul (plane_window_continuous h s M)).continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun _ => B) (Icc (-L) L) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hsum : IntegrableOn (fun p => A * planeWindow T s M p+B) (Icc (-L) L) :=
    hi.add hj
  refine (setIntegral_mono_on (hf.abs.continuousOn.integrableOn_compact isCompact_Icc)
    hsum measurableSet_Icc (fun p hp => hb p (abs_le.mpr hp))).trans ?_
  rw [integral_add hi hj,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc_of_le (neg_le_self hl),smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (plane_window_integral h hs hsl hn) ha)
    (le_of_eq (by ring))

end
end P21481
