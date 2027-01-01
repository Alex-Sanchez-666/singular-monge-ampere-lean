import P21481.MedianRayMonotone
import P21481.MedianProfileBall
import P21481.PlaneLocalTransfer
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ}

theorem median_pullback (hd : 0 < d)
    (hq : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x = {gradient u x})
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0))
    {M R s : ℝ} (hs : 0 < s) (hm : M < R*s)
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l) :
    ∀ᶠ i in l, ∀ x ∈ ball (0:E) 1,
      ‖((a i)^((d:ℝ)⁻¹))⁻¹ • (gradient u x-gradient u 0)‖ ≤ M → ‖x‖ ≤ a i*s^d := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0:E) (s^d))).mp hl.tendstoLocallyUniformlyOn
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    Metric.tendstoUniformlyOn_iff.mp hu _ (sub_pos.mpr hm)] with i hi ht
  intro x hx h
  by_contra! hbad
  have hp := (mul_pos (show 0 < a i from hi) (pow_pos hs d)).trans hbad
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hp)
  have hb := ht ((s^d) • e) (by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),he,mul_one])
  rw [medianProfile_ray hd he hs.le,dist_eq_norm] at hb
  let y := medianZoom d u (a i) ((s^d) • e)
  have h1 : ⟪y,e⟫ ≤ M :=
    (median_ray_monotone (d:=d) hq hi (pow_pos hs d) hx hbad).trans h
  have h2 := real_inner_le_norm ((R*s) • e-y) e
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he] at h2
  change ‖(R*s) • e-y‖ < _ at hb
  linarith
end P21481
