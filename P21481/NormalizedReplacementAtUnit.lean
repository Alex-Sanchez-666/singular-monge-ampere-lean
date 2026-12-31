import P21481.NormalizedSchauder
import P21481.LocalPinchedModel
import P21481.SphereSlopesOfValue
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem normalized_replacement_at_unit (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderModulus E)
    (hd : 1 < Module.finrank ℝ E) {x : E} (hx : ‖x‖ = 1) {K : ℝ} (hk : 0 < K) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ δ > (0:ℝ), ∃ s > (0:ℝ), ∃ C > (0:ℝ), (0:E) ∉ ball x s ∧
    ∀ a ∈ Ioc (0:ℝ) δ, ∀ ε ∈ Icc (0:ℝ) a, ∀ u : EntirePotential μ, u.Pinched ε →
    (∀ y ∈ ball x (1/4), |u.f y - W y| ≤ K*a) →
    ∃ V : E → ℝ, ∀ y ∈ ball x s,
      let U := a⁻¹ • (V-W)
      |u.f y - V y| ≤ C*ε ∧ ContDiffAt ℝ 2 V y ∧
      (fderiv ℝ (gradient V) y).det = (fderiv ℝ (gradient W) y).det ∧
      ContDiffAt ℝ 2 U y ∧ ‖gradient U y‖ ≤ C ∧ ‖fderiv ℝ (gradient U) y‖ ≤ C ∧
      ∀ z ∈ ball x s, ‖fderiv ℝ (gradient U) y - fderiv ℝ (gradient U) z‖ ≤
        C * Real.sqrt ‖y-z‖ := by
  intro W
  obtain ⟨m,hm,B,hB,M,hM,c,hc,A,hA,h⟩ := elliptic_annular_replacement μ dir cmp reg hd
  obtain ⟨n,hn,R,hR,N,hN,hw⟩ := radial_annular_ellipticity μ hd
  let r : ℝ := 1/4
  have hr : 0 < r := by norm_num [r]
  have hb := sphere_annular_ball hx
  have h0 : (0:E) ∉ ball x r := by norm_num [mem_ball,hx,r]
  let s := min c 1 * r
  have hs : 0 < s := by unfold s; positivity
  have hl : s ≤ r := mul_le_of_le_one_left hr.le (min_le_right _ _)
  have hi : ball x s ⊆ ball x (c*r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hi' : ball x (s/2) ⊆ ball x s := ball_subset_ball (half_le_self hs.le)
  obtain ⟨L,hL,hscha⟩ := normalized_schauder sch (lt_min hn hm)
    (lt_max_of_lt_left hR : 0 < max R B) (lt_max_of_lt_left hN : 0 < max N M) hs
  let T := 4*A*r^2
  have ht : 0 < T := by unfold T; positivity
  let C := max T (L*(K+T))
  refine ⟨min (1/2) (A*r^2/8/K),by positivity,s/2,half_pos hs,C,lt_max_of_lt_left ht,
    fun hz => h0 (ball_subset_ball hl (hi' hz)),?_⟩
  intro a ha ε hε u hu herr
  have hp := ha.1
  have he := hε.1
  obtain ⟨h1,h2⟩ := le_min_iff.mp ha.2
  obtain ⟨V,hiV,_,_,hv⟩ := h x r hr hb u.f ε
    (u.convex.subset (subset_univ _) (convex_ball _ _)) he (hε.2.trans h1)
    (fun y hy => (herr y hy).trans (by rw [mul_comm]; exact (le_div_iff₀ hk).mp h2))
    (local_pinched_model μ hd hu h0)
  have hest := hscha x V W a⁻¹ (K+T) (by positivity) (by
    intro y hy
    obtain ⟨hv1,hv2,hv3,hv4,hv5,hv6,hv7⟩ := hv y (hi hy)
    obtain ⟨w1,w2,w3,w4,w5⟩ := hw x r hr hb y (hiV (hi hy))
    refine ⟨hv2,w1,?_,hv4.symm,w2,hv5,fun w => ?_,fun w => ?_,w4.trans (le_max_left _ _),
      hv3.trans (le_max_right _ _),?_⟩
    · change |a⁻¹ * (V y - W y)| ≤ _
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
      have hh := herr y (hiV (hi hy))
      have ht' : |u.f y - V y| ≤ T*a := hv1.trans (by
        unfold T
        rw [mul_right_comm (4*A)]
        exact mul_le_mul_of_nonneg_left hε.2 (by positivity))
      rw [abs_le] at hh ht' ⊢
      constructor <;> linarith
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (w3 w)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hv6 w).1
    intro z hz
    have hh := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (norm_nonneg (y-z)) hs hl)
    exact ⟨(w5 z (hiV (hi hz))).trans (mul_le_mul (le_max_left _ _) hh (by positivity) (by positivity)),
      (hv7 z (hi hz)).trans (mul_le_mul (le_max_right _ _) hh (by positivity) (by positivity))⟩)
  refine ⟨V,?_⟩
  intro y hy
  obtain ⟨hv1,hv2,_,hv4,_⟩ := hv y (hi (hi' hy))
  obtain ⟨h3,h4,h5,h6⟩ := hest y hy
  have hC : L*(K+T) ≤ C := le_max_right _ _
  refine ⟨hv1.trans ?_,hv2,hv4,h3,h4.trans hC,h5.trans hC,fun z hz =>
    (h6 z hz).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  rw [mul_right_comm (4*A)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) he

end P21481
