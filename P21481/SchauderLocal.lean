import P21481.SchauderAbsorb
import P21481.SchauderPairAbsorb
import P21481.SchauderGradient
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

def SchauderLocal (H : E → E →L[ℝ] E) (B J : ℝ) : Prop :=
  (∀ x ∈ ball (0:E) (7/8), ∀ r : ℝ, 0 < r → r ≤ (7/8 - ‖x‖)/2 →
    ∀ M ≥ (0:ℝ), (∀ z ∈ closedBall x r, ‖H z‖ ≤ M) →
      r^2 * ‖H x‖ ≤ B * J + B * Real.sqrt r * r^2 * M) ∧
  (∀ M ≥ (0:ℝ), (∀ p ∈ closedBall (0:E) (3/4), ‖H p‖ ≤ M) →
    ∀ p ∈ ball (0:E) (1/2), ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
      ‖z-p‖ ≤ r/2 → ∀ D ≥ (0:ℝ), (∀ w ∈ closedBall p (2*r), ‖H w - H p‖ ≤ D) →
        ‖H z - H p‖ ≤ B * Real.sqrt r * M + B * (‖z-p‖/r + Real.sqrt r) * D)

theorem schauder_of_local {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ (u : E → ℝ) (J : ℝ), 0 ≤ J →
      (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J) →
      SchauderLocal (fderiv ℝ (gradient u)) B J →
      ∀ y ∈ ball (0:E) (1/2), ‖gradient u y‖ ≤ C*J ∧ ‖fderiv ℝ (gradient u) y‖ ≤ C*J ∧
        ∀ z ∈ ball (0:E) (1/2), ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) z‖ ≤
          C*J * Real.sqrt ‖y-z‖ := by
  obtain ⟨δ,hd,hd',he⟩ := schauder_small_radius hB
  obtain ⟨q,t,A,hq,ht,ht',ha,h1,h2,h3⟩ := schauder_pair_constants hB
  let K := 128*B/δ^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨16+K+A*K,by positivity,?_⟩
  intro u J hj hu hl
  let H := fderiv ℝ (gradient u)
  have hc : ContinuousOn H (closedBall (0:E) (7/8)) := by
    intro y hy
    have h := (hu y (closedBall_subset_ball (by norm_num : (7/8:ℝ) < 1) hy)).1
    exact ((gradient_c_one h).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have hb : ∀ p ∈ closedBall (0:E) (3/4), ‖H p‖ ≤ K*J :=
    schauder_absorb_peak hB hc hl.1 hd hd' he hj
  have hm := mul_nonneg hk.le hj
  have hlarge := mul_nonneg ha.le hm
  intro y hy
  have hg := schauder_gradient_bound hm hj hu hb hy
  have hh := hb y (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by norm_num : (1/2:ℝ) ≤ 3/4)) hy)
  refine ⟨by linarith,by linarith,?_⟩
  intro z hz
  have hp := schauder_pair_absorb hB hm
    (hc.mono (closedBall_subset_closedBall (by norm_num : (3/4:ℝ) ≤ 7/8)))
    hb (hl.2 _ hm hb) hq ht ht' ha h1 h2 h3 hz hy
  exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
end P21481
