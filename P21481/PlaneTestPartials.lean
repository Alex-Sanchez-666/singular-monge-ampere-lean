import P21481.PlaneFlux
import P21481.PlanePhiEquation
import P21481.PlanePhiUpperDP
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planeRow (c P y p : ℝ) := planeTest c P p y

theorem planeTest_partials {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y) (p : ℝ) :
    DifferentiableAt ℝ (planeTest c P p) y ∧
    HasDerivAt (deriv (planeTest c P p)) (-(c/y) * deriv (deriv (planeRow c P y)) p) y ∧
    DifferentiableAt ℝ (planeRow c P y) p ∧ DifferentiableAt ℝ (deriv (planeRow c P y)) p := by
  have hp' := zero_lt_one.trans hp
  let f := fun r x => planePhi c r x y
  have h1 (r : ℝ) (hr : 0 < r) (x : ℝ) : DifferentiableAt ℝ (f r) x :=
    planePhi_dp hc hy hr x
  have h2 (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (deriv (f r)) p := by
    have h : 0 < 4*c*y := by positivity
    have ht := (planeK_conv_dpp (Real.sqrt_pos.mpr h) hr p).differentiableAt
    rw [Real.sq_sqrt h.le] at ht
    exact ht
  have he : deriv (planeRow c P y) = deriv (f P) - deriv (f 1) :=
    funext fun x => deriv_sub (h1 P hp' x) (h1 1 one_pos x)
  have hd := (h2 P hp').sub (h2 1 one_pos)
  have ht : deriv (planeTest c P p) =ᶠ[𝓝 y] deriv (planePhi c P p) - deriv (planePhi c 1 p) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact deriv_sub (planePhi_dy hc ht hp' p).differentiableAt (planePhi_dy hc ht one_pos p).differentiableAt
  refine ⟨(planePhi_dy hc hy hp' p).differentiableAt.sub (planePhi_dy hc hy one_pos p).differentiableAt,
    ?_,(h1 P hp' p).sub (h1 1 one_pos p),by rw [he]; exact hd⟩
  have hh := (planePhi_dyy hc hy hp' p).differentiableAt.hasDerivAt.sub
    (planePhi_dyy hc hy one_pos p).differentiableAt.hasDerivAt
  apply (hh.congr_of_eventuallyEq ht).congr_deriv
  rw [he,deriv_sub (h2 P hp') (h2 1 one_pos)]
  unfold f
  linarith only [planePhi_equation hc hy hp' p,planePhi_equation hc hy one_pos p]

end
end P21481
