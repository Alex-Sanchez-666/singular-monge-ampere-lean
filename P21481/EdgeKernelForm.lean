import P21481.AngularForm
import P21481.EdgeJet
import P21481.JetOperations
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
variable {q k : E → ℝ} {b : ℝ}

theorem edge_kernel_hessian (ho : IsOpen W)
    (hk : ContDiffOn ℝ ∞ k W) (hq : ContDiffOn ℝ ∞ q W)
    (hp : ∀ z ∈ W, q z < 1) (he : ∀ z ∈ W, k z = (1-q z)^(-b))
    (hx : x ∈ W) (v : E) :
    lineSecond k x v =
      b*(1-q x)^(-b-1)*lineSecond q x v +
      b*(b+1)*(1-q x)^(-b-1-1)*(lineFirst q x v)^2 := by
  have hd : LineJet W (fun z => 1-q z) (fun z u => -lineFirst q z u)
      (fun z u => -lineSecond q z u) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using affine_jet (smooth_line_jet ho hq) 1 (-1)
  have h := power_jet hd (fun z hz => sub_pos.mpr (hp z hz)) (-b)
  rw [(jet_unique ho (smooth_line_jet ho hk) h (fun z hz => he z hz) hx v).2]
  ring

theorem edge_kernel_comparison {L U Q p d N : ℝ}
    (hb : 0 < b) (hq : Q < 1) (hN : 0 ≤ N) (hl : L*N ≤ d) (hu : d ≤ U*N) :
    min (b*L) (b*(b+1)) * angularForm (b+1) Q p N ≤
      b*(1-Q)^(-b-1)*d + b*(b+1)*(1-Q)^(-b-1-1)*p^2 ∧
    b*(1-Q)^(-b-1)*d + b*(b+1)*(1-Q)^(-b-1-1)*p^2 ≤
      max (b*U) (b*(b+1)) * angularForm (b+1) Q p N := by
  have hpos := sub_pos.mpr hq
  have h1 : 0 ≤ b*(1-Q)^(-b-1) := by positivity
  have h2 : 0 ≤ (1-Q)^(-b-1)*N := by positivity
  have h3 : 0 ≤ (1-Q)^(-b-1-1)*p^2 := by positivity
  rw [angularForm,show -(b+1) = -b-1 by ring]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl h1,
      mul_le_mul_of_nonneg_right (min_le_left (b*L) (b*(b+1))) h2,
      mul_le_mul_of_nonneg_right (min_le_right (b*L) (b*(b+1))) h3]
  · linarith only [mul_le_mul_of_nonneg_left hu h1,
      mul_le_mul_of_nonneg_right (le_max_left (b*U) (b*(b+1))) h2,
      mul_le_mul_of_nonneg_right (le_max_right (b*U) (b*(b+1))) h3]
end P21481
