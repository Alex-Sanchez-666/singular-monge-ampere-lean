import P21481.AngularFormComparison
import P21481.RadialJet
import P21481.HomogeneousFirst
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem transfer_hessian_bounds {q : E → ℝ} {b L U : ℝ} (a : ℕ)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (hb : 0 < b) (hl : 0 < L) (hu : 0 < U)
    (h : ∀ z ∈ W, ∀ v, let B := angularForm (b+1) (q z) (lineFirst q z v) (‖v‖^2)
      L*B ≤ lineSecond k z v ∧ lineSecond k z v ≤ U*B)
    (hw : w ∈ W) (hq : 0 ≤ q w) (hQ : q w < 1) (v : E) :
    let n := a-1+1+1
    let B := angularForm b (q w) (lineFirst q w v) (‖v‖^2)
    L / ((n:ℝ)+5+2*b) * B ≤ lineSecond (angularIntegral a k) w v ∧
    lineSecond (angularIntegral a k) w v ≤ U / min 1 b * B := by
  intro n B
  let g := fun r : ℝ => r^n * angularForm (b+1) (r^2*q w) (r*lineFirst q w v) (‖v‖^2)
  let f := fun r : ℝ => r^n * lineSecond k (r • w) v
  have hg : IntervalIntegrable g volume 0 1 := angularForm_integrable n b hQ _ _
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
  have hd' := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hd).2
  have hf : IntervalIntegrable f volume 0 1 :=
    weighted_integrable (k:=fun y => lineSecond k y v) n hc h0 hw
      ((hd'.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hh (r : ℝ) (ht : r ∈ Ioo (0:ℝ) 1) : L*g r ≤ f r ∧ f r ≤ U*g r := by
    have hm := segment_mem_domain hc h0 hw (show r ∈ uIcc (0:ℝ) 1 by
      rw [uIcc_of_le zero_le_one]; exact ⟨ht.1.le,ht.2.le⟩)
    obtain ⟨h1,h2⟩ := h _ hm v
    rw [hr w r ht.1,homogeneous_first hs hr w v ht.1] at h1 h2
    unfold g f
    rw [mul_left_comm L,mul_left_comm U]
    exact ⟨mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.1.le _),
      mul_le_mul_of_nonneg_left h2 (pow_nonneg ht.1.le _)⟩
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hg.const_mul L) hf
    (fun r ht => (hh r ht).1)
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf (hg.const_mul U)
    (fun r ht => (hh r ht).2)
  rw [intervalIntegral.integral_const_mul] at h1 h2
  obtain ⟨h3,h4⟩ := angularForm_comparison n (lineFirst q w v) hb hq hQ (sq_nonneg ‖v‖)
  rw [(angular_line_derivatives a ho hc h0 hw hk v).2]
  change L / ((n:ℝ)+5+2*b) * B ≤ (∫ r in (0:ℝ)..1, f r) ∧
    (∫ r in (0:ℝ)..1, f r) ≤ U / min 1 b * B
  constructor
  · refine le_trans ?_ h1
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,mul_comm (∫ r in (0:ℝ)..1, g r)]
    exact mul_le_mul_of_nonneg_left h4 hl.le
  · refine le_trans h2 ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm (∫ r in (0:ℝ)..1, g r)]
    exact mul_le_mul_of_nonneg_left h3 hu.le
end P21481
