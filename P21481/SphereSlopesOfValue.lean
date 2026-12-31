import P21481.AffineFitDecay
import P21481.LastScaleSlope
import P21481.FlatnessParameters
import P21481.FlatnessStopping
import P21481.LocalPinchedModel
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem sphere_slopes_of_value (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ L > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
    ∀ x : E, ‖x‖ = 1 → (∀ y ∈ ball x (1/4), |u.f y - W y| ≤ K*ε) →
    ∀ p ∈ slopes univ u.f x, ‖p - gradient W x‖ ≤ L*ε := by
  intro W
  obtain ⟨δ,hδ,c,hc,C,hC,_,_,_,_,_,_,h⟩ := replacement_lemma μ dir cmp reg sch hd
  obtain ⟨q,hq,hq',hqc,h1,M,hm,hk,h2,ρ,hρ,h3⟩ := flatness_parameters hc hC hδ hK
  obtain ⟨_,_,B,hB,_,_,hw⟩ := radial_annular_ellipticity μ hd
  have hM : 0 < M := by linarith
  refine ⟨ρ^2,by positivity,4*C*M+4*M+2*B,by positivity,?_⟩
  intro ε he u hu x hx hf p hp
  have hball := sphere_annular_ball hx
  have hw' := hw x (1/4) (by norm_num) hball
  rcases he.1.eq_or_lt with he0|he0
  · subst ε
    have heq : u.f =ᶠ[𝓝 x] W := by
      filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ) < 1/4)] with y hy
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hf y hy))
    have hdw := (hw' x (mem_ball_self (by norm_num))).1.differentiableAt (by norm_num)
    have heq' := gradient_eq_slope isOpen_univ (mem_univ x) (hdw.congr_of_eventuallyEq heq) hp
    rw [← heq',heq.gradient_eq,sub_self,norm_zero,mul_zero]
  let P := fun s : ℝ => ∃ (g : E) (k : ℝ), ‖g‖ ≤ 4*C*M*ε*(1-s) ∧
    ∀ y ∈ ball x (s^2), |removePlane u.f g k y - W y| ≤ M*ε*s^3
  have hi (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) : ball x (s^2) ⊆ ball x (1/4) :=
    ball_subset_ball (by nlinarith)
  have h0 : P (1/2) := by
    refine ⟨0,0,by rw [norm_zero]; positivity,?_⟩
    intro y hy
    simp only [removePlane,inner_zero_left,add_zero,sub_zero]
    have hh := hf y (hi (1/2) (by norm_num) le_rfl hy)
    linarith [mul_le_mul_of_nonneg_right hk he0.le]
  have step (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) (hr : ε < s^2) (hP : P s) : P (q*s) := by
    obtain ⟨g,k,hg,hfit⟩ := hP
    have hsub := hi s hs hs'
    have hz : (0:E) ∉ ball x (s^2) := by
      intro hz
      have := (hball 0 (hsub hz)).1
      norm_num at this
    have hs1 : s ≤ 1 := by linarith
    obtain ⟨V,_,_,hv⟩ := h x _ (by positivity : 0 < s^2)
      (fun y hy => hball y (hsub hy)) u.f g k ε (M*ε*s^3)
      (u.convex.subset (subset_univ _) (convex_ball _ _)) he0.le (by positivity)
      (flatness_smallness hs hs1 hρ hM h3 he.2 hr) hfit (local_pinched_model μ hd hu hz)
    refine affine_fit_decay (V := V) (k := k) hs hs1 hq hq' hm hC h1 h2 he0.le hg ?_
    intro y hy
    have hy' := ball_subset_ball (mul_le_mul_of_nonneg_right hqc (sq_nonneg s)) hy
    obtain ⟨he',hd',hv',_⟩ := hv y hy'
    exact ⟨he',hv'.sub (hw' y (hsub (by
      exact ball_subset_ball (mul_le_of_le_one_left (sq_nonneg s) (by nlinarith : q^2 ≤ 1)) hy))).1,hd'⟩
  obtain ⟨s,hs,hs',hr,g,k,hg,hfit⟩ := flatness_stopping hq (by linarith) he0 P h0 step
  apply last_scale_slope hs (by linarith) hr hM hC hB hp hg hfit
  intro y hy
  have hh := hw' y (hi s hs hs' hy)
  exact ⟨hh.1,hh.2.2.2.1⟩

end P21481
