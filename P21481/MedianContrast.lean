import P21481.ContrastGraph
import P21481.ContrastModel
import P21481.ContrastTangent
import P21481.MedianZoomBound
import P21481.MedianEscape
import P21481.MedianRootScale
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contrast_limsup {g : ℝ → E → E} {c : ℝ}
    (h : ∀ ε > c, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ sphere (0:E) 1, ‖g a x - x‖ < ε) :
    limsup (fun a => sSup ((fun x => ‖g a x - x‖) '' sphere (0:E) 1)) (𝓝[>] 0) ≤ c := by
  apply le_of_forall_gt
  intro η hη
  obtain ⟨ε,he,hlt⟩ := exists_between hη
  apply lt_of_le_of_lt _ hlt
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x:=0) ?_)
  · filter_upwards [h ε he] with a ha
    apply csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _)
    rintro _ ⟨x,hx,rfl⟩
    exact (ha x hx).le
  intro a
  apply Real.sSup_nonneg
  rintro _ ⟨x,_,rfl⟩
  exact norm_nonneg _

theorem median_contrast
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (ma : EntireAlexandrovMeasure μ) (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let ω := μ.real (ball (0:E) 1)
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ (u p : E → ℝ) (X : Set E),
      ConvexOn ℝ (ball (0:E) 1) u →
      (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)) →
      IsOpen X → Convex ℝ X → (∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X) →
      AEMeasurable p μ → (∀ᵐ y ∂μ, 0 ≤ p y) →
      (∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) →
      ContactSum X u → ∀ V ∈ 𝓝 (gradient u 0), ∀ b > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) e,
      (∀ᵐ y ∂μ, y ∈ X ∩ V → 1-δ ≤ p y / b ∧ p y / b ≤ 1+δ) →
      gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      limsup (fun a : ℝ => sSup ((fun x => ‖((b*ω/a)^((d:ℝ)⁻¹)) •
        (gradient u (a • x) - gradient u 0) - x‖) '' sphere (0:E) 1)) (𝓝[>] 0) ≤ C*δ := by
  intro d ω
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hw : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have : NeZero (Module.finrank ℝ E) := ⟨hd0.ne'⟩
  obtain ⟨e,he,C,hC,hmod⟩ := contrast_model dir cmp reg sch modulus spec ae be alex bl bm' bm hd
  refine ⟨min e (min (1/2) (1/(2*C))),by positivity,C,hC,?_⟩
  rintro u p X hc hlaw ho hx hfull hp hn hb rock V hv b hb' δ ⟨hδ,hsmall⟩ h
  obtain ⟨he',hsmall'⟩ := le_min_iff.mp hsmall
  obtain ⟨hhalf,hC'⟩ := le_min_iff.mp hsmall'
  have hlt : C*δ < 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hC'
    nlinarith
  let H := (b*ω)^((d:ℝ)⁻¹)
  let g := fun (a : ℝ) (x : E) => ((b*ω/a)^((d:ℝ)⁻¹)) • (gradient u (a • x) - gradient u 0)
  have heps (ε : ℝ) (hε : C*δ < ε) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ sphere (0:E) 1, ‖g a x - x‖ < ε := by
    have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ sphere (0:E) 1,
        ‖H • medianZoom d u (s^d) x - x‖ < ε := by
      apply Filter.mem_iff_ultrafilter.mpr
      intro F hF
      obtain ⟨U,ht,hg,hu⟩ := contrast_tangent ma hc hlaw hx hfull hp hn hb hd rfl hv hb' hδ hhalf h hF
      obtain ⟨M,hM⟩ := median_zoom_bound hc hlaw hx hfull ho hb rock hd rfl (isCompact_sphere (0:E) 1)
      refine contrast_graph (D:=fun r => tangentDomain d r (ball (0:E) 1))
        (g:=fun r => medianZoom d u (r^d)) F (hmod b hb' δ ⟨hδ,he'⟩ U hu hg)
        ht ?_ (isCompact_sphere (0:E) 1) (hM.filter_mono hF) hε
      intro z
      exact ((tangent_eventually hd0 (isCompact_singleton (x:=z)) (ball_mem_nhds (0:E) one_pos)).mono
        (fun _ h' => h' z (mem_singleton _))).filter_mono hF
    filter_upwards [self_mem_nhdsWithin,(median_root_scale tendsto_id hd0).eventually hs] with a ha ha'
    have ha0 : 0 < a := ha
    change ∀ x ∈ sphere (0:E) 1, ‖H • medianZoom d u ((a^((d:ℝ)⁻¹))^d) x - x‖ < ε at ha'
    rw [Real.rpow_inv_natCast_pow ha0.le hd0.ne'] at ha'
    intro x hx'
    have hh := ha' x hx'
    unfold H medianZoom at hh
    rw [smul_smul,← div_eq_mul_inv,← Real.div_rpow (by positivity) ha0.le] at hh
    exact hh
  obtain ⟨a,ha,ha',ha''⟩ := ((heps 1 hlt).and
    ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)))).exists
  obtain ⟨_,_,hm,_⟩ := median_scale_convex_support hd rfl hc hlaw hx hfull hb
  have hi := median_escape (range_topology hd rfl hc hlaw ho hx hfull hb rock) ho hx hm
    (show 0 < a from ha') ha'' (by
      intro x hx' heq
      have h1 := ha x (mem_sphere_zero_iff_norm.mpr hx')
      simp [g,heq,hx'] at h1)
  exact ⟨hi.1,hi.2,contrast_limsup heps⟩
end P21481
