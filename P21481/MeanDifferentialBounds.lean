import P21481.MeanDifferential
import P21481.SegmentNormBound
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem mean_differential_bounds {F : X → ℝ} (hf : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ K > (0:ℝ), (∀ A B : X, ‖A‖ ≤ R → ‖B‖ ≤ R → ‖meanDifferential F A B‖ ≤ K) ∧
    ∀ A B C D : X, ‖A‖ ≤ R → ‖B‖ ≤ R → ‖C‖ ≤ R → ‖D‖ ≤ R →
      ∀ δ ≥ (0:ℝ), ‖A-C‖ ≤ δ → ‖B-D‖ ≤ δ →
      ‖meanDifferential F A B - meanDifferential F C D‖ ≤ K*δ := by
  let G := fderiv ℝ F
  have hg : ContDiff ℝ 1 G := hf.fderiv_right (by norm_num)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨L,hL⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:X) R) (isCompact_closedBall _ _)
  let K := max M ((L:ℝ)+1)
  have hk : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let p := fun A B : X => fun t : ℝ => A + t • (B-A)
  have hi (A B : X) : IntegrableOn (fun t => G (p A B t)) (Ioc (0:ℝ) 1) :=
    (hg.continuous.comp (by unfold p; fun_prop : Continuous (p A B))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hm {A B : X} {t : ℝ} (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R) (ht : t ∈ Ioc (0:ℝ) 1) :
      p A B t ∈ closedBall (0:X) R := mem_closedBall_zero_iff.mpr (segment_norm_bound ht ha hb)
  refine ⟨K,hk,?_,?_⟩
  · intro A B ha hb
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
      (f := fun t => G (p A B t)) (by simp) (fun _ ht => hM _ (hm ha hb ht))
    exact (show ‖meanDifferential F A B‖ ≤ M by simpa [meanDifferential,G,p,Real.volume_real_Ioc] using h).trans (le_max_left _ _)
  intro A B C D ha hb hc hd δ hδ h1 h2
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ‖G (p A B t) - G (p C D t)‖ ≤ K*δ := by
    have h := hL.dist_le_mul _ (hm ha hb ht) _ (hm hc hd ht)
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul (by unfold K; exact le_trans (by linarith) (le_max_right _ _))
      (segment_difference_bound ht h1 h2) (norm_nonneg _) hk.le)
  unfold meanDifferential
  rw [← integral_sub (hi A B) (hi C D)]
  simpa [G,p,Real.volume_real_Ioc] using (norm_setIntegral_le_of_norm_le_const
    (μ := volume) (f := fun t => G (p A B t) - G (p C D t)) (s := Ioc (0:ℝ) 1) (by simp) he)

end P21481
