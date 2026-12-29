import P21481.EdgePositiveBounds
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E}

theorem angular_size_bounds {a l : ℕ} {q k : E → ℝ} {m τ : ℝ}
    (ha : 0 < a) (hl : 2 ≤ l) (hm : m < 1)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hk : ContDiffOn ℝ ∞ k W) (hp : ∀ w ∈ W, 0 ≤ k w)
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hcont : Continuous q)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (he : ∀ z ∈ W, m < q z → k z = (1-q z)^(-(l:ℝ)⁻¹))
    (ht : 0 < τ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ W,
      let S := ((1-q z)^((l:ℝ)⁻¹))^2 *
        (((a:ℝ)+τ*k z)^2 + τ^2 * ‖gradient (angularIntegral a k) z‖^2)
      c ≤ S ∧ S ≤ C := by
  obtain ⟨U,G,hu,hf,hq,hG,hx,_⟩ :=
    angular_gradient_extension ha hl hm ho hc h0 hk hW hcont hs hr he
  let d := fun z => (1-q z)^((l:ℝ)⁻¹)
  let D := gradient (angularIntegral a k)
  let F := fun z => (d z*((a:ℝ)+τ*k z))^2 + τ^2 * ‖d z • D z‖^2
  let B := fun z => (d z*(a:ℝ)+τ)^2 + τ^2 * ‖G (z,d z)‖^2
  have hd : Continuous d :=
    (continuous_const.sub hcont).rpow_const fun _ => Or.inr (by positivity)
  have hg : ContDiffOn ℝ ∞ D W :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (angularIntegral_smooth a ho hc h0 hk)).2
  have hi : ContinuousOn F W :=
    ((hd.continuousOn.mul (continuousOn_const.add (continuousOn_const.mul hk.continuousOn))).pow 2).add
      (continuousOn_const.mul ((hd.continuousOn.smul hg.continuousOn).norm.pow 2))
  have hpos (z : E) (h : z ∈ W) : 0 < d z :=
    Real.rpow_pos_of_pos (sub_pos.mpr ((hW z).mp h)) _
  have hp' (z : E) (h : z ∈ W) : 0 < F z := by
    have := hp z h
    have := hpos z h
    unfold F
    positivity
  have hb (z : E) (h : z ∈ frontier W) : ContinuousAt B z ∧ 0 < B z := by
    obtain ⟨h1,h2⟩ := hG z ⟨h.1,hf h⟩
    have h3 : ContinuousAt (fun y => G (y,d y)) z :=
      h1.continuousAt.comp (f:=fun y => (y,d y)) (continuous_id.prodMk hd).continuousAt
    refine ⟨(((hd.continuousAt.mul continuousAt_const).add continuousAt_const).pow 2).add
      (continuousAt_const.mul (h3.norm.pow 2)),?_⟩
    have hn : 0 < ‖G (z,d z)‖ := norm_pos_iff.mpr h2
    unfold B
    positivity
  have heq (z : E) (h : z ∈ W ∩ U) : F z = B z := by
    have hm' : d z*k z = 1 := by
      rw [he z h.1 (hq z h.2).2,Real.rpow_neg (sub_pos.mpr ((hW z).mp h.1)).le]
      exact mul_inv_cancel₀ (hpos z h.1).ne'
    have ht' : G (z,d z) = d z • D z := hx z h
    unfold F B
    rw [ht',mul_add,mul_left_comm (d z) τ,hm',mul_one]
  obtain ⟨c,C,hc',hC,h⟩ := edge_positive_bounds ho hw h0 hu hf hi hp' hb heq
  refine ⟨c,C,hc',hC,?_⟩
  intro z hz
  have hh := h z hz
  unfold F at hh
  rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at hh
  change c ≤ d z ^ 2 * (((a:ℝ)+τ*k z)^2 + τ^2 * ‖D z‖^2) ∧
    d z ^ 2 * (((a:ℝ)+τ*k z)^2 + τ^2 * ‖D z‖^2) ≤ C
  rw [mul_add,mul_left_comm (d z ^ 2) (τ^2)]
  exact hh
end P21481
