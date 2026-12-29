import P21481.KernelPowers
import P21481.KernelHessian
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff

theorem cone_kernel_data {q : V → ℝ} {c : ℝ}
    (ha : 0 < a) (hl : 2 ≤ l)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hcont : Continuous q)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (hc' : 0 < c) (hq2 : ∀ w ∈ W, 0 < q w → ∀ v, c*‖v‖^2 ≤ lineSecond q w v) :
    let k := coneKernel (l:ℝ)⁻¹ q
    ContDiffOn ℝ ∞ k W ∧ (∀ w ∈ W, 0 ≤ k w) ∧
    (∀ M : ℝ, IsClosed {w ∈ W | k w ≤ M}) ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  intro k
  have hβ : 0 < (l:ℝ)⁻¹ := by positivity
  have hut : ∀ z ∈ W, q z < 1 := fun z hz => (hW z).mp hz
  have hk : ContDiffOn ℝ ∞ k W :=
    fun z hz => (coneKernel_smooth hcont hβ hs (hut z hz)).contDiffWithinAt
  have hp : ∀ w ∈ W, 0 ≤ k w := fun w _ => (coneKernel_positive _ _ w).le
  obtain ⟨m,hm,he⟩ := coneKernel_edge hut hw hβ
  refine ⟨hk,hp,kernel_closed_sublevels hW hcont hk.continuousOn hβ hm he,?_⟩
  let C := min c (min 2 ((l:ℝ)⁻¹*c))
  have hC : 0 < C := by unfold C; positivity
  refine cone_powers_of_kernel ha hl hm ho hw hc h0 hk hp hW hcont hs hr he hC ?_ ?_
  · intro w hw' v
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (coneKernel_hessian ho hcont hut hβ hs hc' hq2 hw' v)
  · intro w hw' hq v
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hq2 w hw' hq v)
end P21481
