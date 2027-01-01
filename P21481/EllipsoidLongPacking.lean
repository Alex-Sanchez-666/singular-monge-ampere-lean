import P21481.FastDomain
import P21481.BandPacking
import P21481.ConePackedBall
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem block_ellipsoid_inner (V : Submodule ℝ E) {R L : ℝ} (hr : 0 < R) (hl : R ≤ L) :
    ball (0:E) R ⊆ blockEllipsoid V R L := by
  intro x hx
  rw [mem_ball,dist_zero_right] at hx
  have hp := hr.trans_le hl
  have hc : 0 ≤ (L/R)^2 - 1 := sub_nonneg.mpr (one_le_pow₀ ((one_le_div hr).mpr hl))
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le x) 2) hc
  have h2 : L/R * ‖x‖ < L := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hx hp
  have h3 := pow_lt_pow_left₀ h2 (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at h3
  change ‖x‖^2 + ((L/R)^2-1)*‖V.starProjection x‖^2 < L^2
  linarith

theorem block_first_radius (V : Submodule ℝ E) {R L : ℝ} (hr : 0 < R) (hl : R ≤ L)
    {x : E} (hx : x ∈ V) (h : x ∈ blockEllipsoid V R L) : ‖x‖ < R := by
  change ‖x‖^2 + ((L/R)^2-1)*‖V.starProjection x‖^2 < L^2 at h
  rw [V.starProjection_eq_self_iff.mpr hx] at h
  have hp := hr.trans_le hl
  have h1 : (L/R * ‖x‖)^2 < L^2 := by rw [mul_pow]; linarith
  have h2 : L/R * ‖x‖ < L := by nlinarith [norm_nonneg x]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hr] at h2
  exact lt_of_mul_lt_mul_left h2 hp.le

variable [MeasurableSpace E] [BorelSpace E]

theorem ellipsoid_long_packing (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) {g : E} (hg : g ∈ Vᗮ) (hu : ‖g‖ = 1)
    {R L : ℝ} (hr : 1 ≤ R) (hl : R ≤ L) {N : ℕ} (hn : 2*(N:ℝ) ≤ L) :
    (N:ℝ≥0∞) * μ (ball (0:E) (1/2)) ≤ μ (blockEllipsoid V R L) := by
  have hp := zero_lt_one.trans_le hr
  have hz : V.starProjection g = 0 := by
    have h := Vᗮ.starProjection_eq_self_iff.mpr hg
    rw [V.starProjection_orthogonal_val] at h
    exact sub_eq_self.mp h
  let F (i : Fin N) := ball ((0:E) + (i.val:ℝ) • g) (1/2)
  apply band_packing μ F
  · intro i
    unfold F
    exact (μ.addHaar_ball_center _ _).symm.le
  · exact fun _ => measurableSet_ball
  · intro i x hx
    have hlt : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    have hy : (2*(i.val:ℝ)) • g ∈ blockEllipsoid V R L := by
      unfold blockEllipsoid
      simp only [mem_ofPred_eq,map_smul,hz,smul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero,add_zero,norm_smul,hu,mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2*(i.val:ℝ))]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have hx' : (2:ℝ) • (x - (i.val:ℝ) • g) ∈ ball (0:E) R := by
      simp only [F,mem_ball,zero_add,dist_eq_norm] at hx
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    have hcv := (block_ellipsoid_data V hp hl).2.2.1
    have h := hcv hy (block_ellipsoid_inner V hp hl hx')
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert h using 1
    module
  intro i j hij
  exact packed_ball_disjoint 0 g 1 one_pos hu (ne_of_lt (show i.val < j.val from hij))

end P21481
