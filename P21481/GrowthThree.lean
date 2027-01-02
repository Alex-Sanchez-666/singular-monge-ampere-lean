import P21481.Liouville
import P21481.LogGrowthOfBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

variable [MeasurableSpace E] [BorelSpace E]

theorem growth_in_dimension_three (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = 3)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ) :
    let growth := fun R : ℝ => Real.log (sphereMaximum u.f R) / Real.log R
    let profile := fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R
    (Tendsto growth atTop (𝓝 (4/3:ℝ)) ∧
      u.f = D^((3:ℝ)⁻¹) • modelRadial 3 (μ.real (ball (0:E) 1))) ∨
    (Tendsto growth atTop (𝓝 (3/2:ℝ)) ∧
      ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
        TendstoLocallyUniformly profile
          (fun x => ‖V.orthogonalProjectionOnto x‖^(3/2:ℝ)) atTop ∧
        ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
          closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J) ∨
    (Tendsto growth atTop (𝓝 (2:ℝ)) ∧
      ∃ V : Submodule ℝ E, Module.finrank ℝ V = 1 ∧
        TendstoLocallyUniformly profile
          (fun x => ‖V.orthogonalProjectionOnto x‖^2) atTop) := by
  intro growth profile
  obtain ⟨e,he,C,_,H⟩ := liouville μ dir cmp reg sch modulus spec ae be alex bl bm' bm
    (by rw [hd]; norm_num)
  have pin : u.PinchedAt D 0 := by
    intro S _
    simp [hu]
  obtain ⟨alt,_,rad⟩ := H D hD 0 ⟨le_rfl,he.le⟩ u pin
  rcases alt with h|h
  · left
    have heq := (rad rfl h).1
    rw [hd] at heq
    simp only [Nat.cast_ofNat] at heq
    refine ⟨?_,heq⟩
    let ω := μ.real (ball (0:E) 1)
    have hw : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
    let c := D^((3:ℝ)⁻¹) * (1 / ω)^((3:ℝ)⁻¹) / (1 + (3:ℝ)⁻¹)
    have hc : 0 < c := by unfold c; positivity
    apply log_growth_of_bounds hc hc
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    obtain ⟨x,hx,hM⟩ := scaled_sphere_maximizer (continuousOn_univ.mp (u.convex.continuousOn isOpen_univ)) R
    have hval : sphereMaximum u.f R = c * R^(4/3:ℝ) := by
      rw [← hM hr,heq,Pi.smul_apply,smul_eq_mul,modelRadial,norm_smul,
        Real.norm_of_nonneg hr.le,hx,mul_one]
      unfold c ω
      rw [show (1 + ((↑(3:ℕ):ℝ)⁻¹)) = 4/3 by norm_num]
      simp only [Nat.cast_ofNat]
      ring
    exact ⟨hval.ge,hval.le⟩
  right
  obtain ⟨k,hk,V,hV,_,hg,hc,hp⟩ := h
  have hlt : k.val < 3 := lt_of_lt_of_eq k.isLt hd
  rcases show k.val = 1 ∨ k.val = 2 by omega with h1|h2
  · right
    refine ⟨?_,V,hV.trans h1,?_⟩
    · simpa [growth,h1,show (1:ℝ)+1=2 by norm_num] using hg
    · have hpow : (1:ℝ)+1/(k.val:ℝ) = 2 := by rw [h1]; norm_num
      have ht := hp rfl
      rw [hpow] at ht
      simpa [profile] using ht
  · left
    have hpow : (1:ℝ)+1/(k.val:ℝ) = 3/2 := by rw [h2]; norm_num
    refine ⟨?_,V,hV.trans h2,?_,(hc h2.ge).2⟩
    · rw [hpow] at hg
      exact hg
    · have ht := hp rfl
      rw [hpow] at ht
      exact ht

end P21481
