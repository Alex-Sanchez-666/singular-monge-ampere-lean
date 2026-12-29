import P21481.CompactPower
import P21481.CollarPower
import P21481.PowerLines
import P21481.JetOperations
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


def SquareEstimates (γ M k p q R r s : ℝ) : Prop :=
  (0 ≤ q ∧ p^2 ≤ M*q ∧ r^2 ≤ M*q ∧ -s ≤ M*q) ∨
  (0 < k ∧ 0 < R ∧ (1+γ)*p^2 ≤ k*q ∧ (1+γ/2)*r^2 ≤ R*s)

theorem square_sum_concave {R : E → ℝ} {r s : E → E → ℝ} {a τ M : ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ha : 1 ≤ a) (hc : Convex ℝ W)
    (hk : LineJet W f p q) (hR : LineJet W R r s)
    (hp : ∀ w ∈ W, 0 ≤ f w) (hr : ∀ w ∈ W, 0 ≤ R w)
    (hb : ∀ w ∈ W, ∀ v, SquareEstimates γ M (f w) (p w v) (q w v) (R w) (r w v) (s w v))
    (ht : 0 < τ) (ht' : τ ≤ 1) (hs : 20*τ*M ≤ 1) :
    ConcaveOn ℝ W (fun w => ((a+τ*f w)^2+τ^2*R w)^(-(γ/2))) := by
  have hj := add_jet (square_jet (affine_jet hk a τ)) (affine_jet hR 0 (τ^2))
  simp only [zero_add] at hj
  have ha' : 0 < a := zero_lt_one.trans_le ha
  refine concave_power_of_lines (by positivity) hc ?_ hj ?_
  · intro w hw
    have hf := hp w hw
    have := hr w hw
    positivity
  intro w hw v
  rcases hb w hw v with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · exact compact_square_bound hg' (ha.trans (le_add_of_nonneg_right
      (mul_nonneg ht.le (hp w hw)))) (hr w hw) h1 h2 h3 h4 ht ht' hs
  · exact collar_square_bound hg ha' h1 h2 h3 h4 ht
end P21481
