import P21481.RadialAnnularEllipticity
import P21481.SchauderEqualDet
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replacement_lemma (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (g : E) (k ε η : ℝ), ConvexOn ℝ (ball x r) U →
    0 ≤ ε → 0 ≤ η → η/r^2 + ε ≤ δ →
    (∀ y ∈ ball x r, |removePlane U g k y - W y| ≤ η) →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ V : E → ℝ,
      let D := ball x (c*r)
      let H := fderiv ℝ (gradient V)
      D ⊆ ball x r ∧ ConvexOn ℝ D V ∧
      ∀ y ∈ D, |removePlane U g k y - V y| ≤ C*ε*r^2 ∧
        (|(V-W) y| + r*‖gradient (V-W) y‖ + r^2*‖fderiv ℝ (gradient (V-W)) y‖ ≤ C*(η+ε*r^2)) ∧
        ContDiffAt ℝ 2 V y ∧ (H y).det = (fderiv ℝ (gradient W) y).det ∧
        (∀ w, m*‖w‖^2 ≤ ⟪H y w,w⟫ ∧ ⟪H y w,w⟫ ≤ B*‖w‖^2) ∧
        ∀ z ∈ D, ‖H y - H z‖ ≤ M * Real.sqrt (‖y-z‖/r) := by
  intro W
  obtain ⟨m,hm,B,hB,M,hM,c,hc,A,hA,h⟩ := elliptic_annular_replacement μ dir cmp reg hd
  obtain ⟨n,hn,R,hR,N,hN,hw⟩ := radial_annular_ellipticity μ hd
  let s := min c 1
  have hs : 0 < s := lt_min hc one_pos
  obtain ⟨K,hK,hsch⟩ := schauder_equal_det sch (lt_min hn hm)
    (lt_max_of_lt_left hR : 0 < max R B) (lt_max_of_lt_left hN : 0 < max N M) hs (min_le_right _ _)
  let C := 4*A + K*(1+4*A)
  refine ⟨min (A/8) (1/2),by positivity,s/2,by positivity,C,by unfold C; positivity,
    m,hm,B,hB,M,hM,?_⟩
  intro x r hr hr' U g k ε η hu he hη hδ herr hma
  have hε : ε ≤ 1/2 := by linarith [(le_min_iff.mp hδ).2,div_nonneg hη (sq_nonneg r)]
  have hsmall : η ≤ A*r^2/8 := by
    have hh := (div_le_iff₀ (by positivity : 0 < r^2)).mp
      (show η/r^2 ≤ A/8 by linarith [(le_min_iff.mp hδ).1])
    linarith
  let u := removePlane U g k
  obtain ⟨V,hi,hcv,_,hv⟩ := h x r hr hr' u ε (remove_plane_convex hu g k) he hε
    (fun y hy => (herr y hy).trans hsmall) (by
      intro D hD hf
      unfold u
      rw [remove_plane_mass]
      exact hma D hD hf)
  have hsub : ball x (s*r) ⊆ ball x (c*r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hsub' : ball x (s/2*r) ⊆ ball x (c*r) :=
    (ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith : s/2 ≤ s) hr.le)).trans hsub
  have hest := hsch x r hr V W (η+4*A*ε*r^2) (by positivity) (by
    intro y hy
    have hy' := hsub hy
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hv y hy'
    obtain ⟨w1,w2,w3,w4,w5⟩ := hw x r hr hr' y (hi hy')
    refine ⟨h2,w1,?_,h4.symm,w2,h5,fun w => ?_,fun w => ?_,w4.trans (le_max_left _ _),
      h3.trans (le_max_right _ _),?_⟩
    · have hh := herr y (hi hy')
      change |u y - W y| ≤ η at hh
      rw [abs_le] at h1 hh ⊢
      constructor <;> linarith
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (w3 w)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h6 w).1
    intro z hz
    exact ⟨(w5 z (hi (hsub hz))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (h7 z (hsub hz)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩)
  refine ⟨V,hsub'.trans hi,hcv.subset hsub' (convex_ball _ _),?_⟩
  intro y hy
  obtain ⟨h1,h2,_,h4,_,h6,h7⟩ := hv y (hsub' hy)
  refine ⟨h1.trans ?_,(hest y hy).trans ?_,h2,h4,h6,fun z hz => h7 z (hsub' hz)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) he) (sq_nonneg r)
  unfold C
  linarith [show 0 ≤ 4*A*(η+ε*r^2) by positivity,
    show 0 ≤ K*(4*A*η+ε*r^2) by positivity]

end P21481
