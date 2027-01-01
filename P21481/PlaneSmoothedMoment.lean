import P21481.PlanePhiSmallDecay
open MeasureTheory
namespace P21481
noncomputable section

def planeSmoothedMoment (c P y : ℝ) (q : ℝ → ℝ) :=
  -(∫ p, deriv (fun x => planePhi c P x y) p * q p)

theorem plane_phi_large_dp {c y s P : ℝ} (hp : 0 < P) (hs : P ≤ s)
    (he : s^2 = 4*c*y) (p : ℝ) :
    |deriv (fun x => planePhi c P x y) p - deriv (planeK (s^2)) p| ≤
      4848*s*P/(s+|p|)^4 := by
  unfold planePhi
  rw [← he]
  exact planeK_derivative_error hp hs p
end
end P21481
