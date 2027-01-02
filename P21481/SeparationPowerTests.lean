import P21481.SpherePowerMoment
import P21481.MomentSeparation
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

theorem sphere_moment_nonzero (J : X →L[ℝ] ℝ)
    (hp : ∀ H : X, (∀ y, 0 ≤ H y) → (∃ y, 0 < H y) → 0 < J H)
    (F : X) (hf : F ≠ 0) :
    ∃ p : sphere (0:E) 1, ∃ k : ℕ, J (sphereProbe p ^ k * F) ≠ 0 := by
  have hex : ∃ p, F p ≠ 0 := by
    by_contra! h
    exact hf (ContinuousMap.ext h)
  obtain ⟨p,ha⟩ := hex
  refine ⟨p,?_⟩
  rcases ha.lt_or_gt with hn|hn
  · obtain ⟨k,hk⟩ := sphere_positive_moment J hp (-F) p (neg_pos.mpr hn)
    exact ⟨k,by simpa only [mul_neg,map_neg,neg_ne_zero] using hk⟩
  exact sphere_positive_moment J hp F p hn

/-- Separation follows from strict positivity and the integration identity
tested only on powers of individual linear forms. -/
theorem separation_of_power_tests (J : X →L[ℝ] ℝ)
    (hp : ∀ H : X, (∀ y, 0 ≤ H y) → (∃ y, 0 < H y) → 0 < J H)
    (hr : ∀ (p : sphere (0:E) 1) (n : ℕ) U V, AngularLaplacianPair U V →
      J (sphereProbe p ^ n * V) =
        modeValue (Module.finrank ℝ E) n * J (sphereProbe p ^ n * U) +
        ((n:ℝ)*(n-1)) * J (sphereProbe p ^ (n-2) * U)) :
    SphericalHarmonicSeparation E := by
  apply separation_of_moments
  intro F hF
  obtain ⟨p,k,hk⟩ := sphere_moment_nonzero J hp F hF
  let M (n : ℕ) : X →L[ℝ] ℝ := J.comp (ContinuousLinearMap.mul ℝ X (sphereProbe p ^ n))
  refine ⟨M,fun n => (n:ℝ)*(n-1),⟨k,hk⟩,?_,hr p⟩
  intro n hn
  interval_cases n <;> norm_num
end P21481
