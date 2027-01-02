import P21481.MedianRigidity
import P21481.MedianEntireTangent
import P21481.MedianModelSlopes
import P21481.MedianZoomBound
import P21481.MedianUniformSlopes
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_tangent_forward
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0))
    (hw : MedianWeakStar μ X p (gradient u 0) b (fun i => (a i)^((d:ℝ)⁻¹)) l) :
    TendstoLocallyUniformly (fun i => medianZoom d u (a i))
      (medianProfile d ((1/(b*μ.real (ball 0 1)))^((d:ℝ)⁻¹))) l := by
  let s := fun i => (a i)^((d:ℝ)⁻¹)
  let G := medianProfile (E:=E) d ((1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹))
  have hd' : 0 < d := by omega
  have hs : Tendsto s l (𝓝[>] 0) := median_root_scale ha hd'
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hk
  have hlim (F : Ultrafilter ℝ) (hF : (F : Filter ℝ) ≤ l.map s) :
      TendstoUniformlyOn (fun r : ℝ => medianZoom d u (r^d)) G (F : Filter ℝ) K := by
    have h0 : (F : Filter ℝ) ≤ 𝓝[>] 0 := hF.trans hs
    have hw' : MedianWeakStar μ X p (gradient u 0) b id F := by
      intro f hf hf'
      apply Tendsto.mono_left _ hF
      rw [tendsto_map'_iff]
      exact hw f hf hf'
    obtain ⟨U,ht,hg,hm⟩ := median_entire_tangent hc hlaw hx hfull hp hn ho hz hb hd he hb' h0 hw'
    have hmodel : U.f = (b⁻¹)^((d:ℝ)⁻¹) • modelRadial d (μ.real (ball (0:E) 1)) := by
      subst d
      exact median_rigidity dir cmp reg sch modulus spec ae be alex bl bm' bm hd hb' hm hg
    have hu (x y : E) (hy : y ∈ slopes univ U.f x) : y = G x :=
      median_model_slopes hb' hm hd' hmodel hy
    have hG (x : E) : G x ∈ slopes univ U.f x := by
      obtain ⟨y,hy⟩ := slopes_nonempty isOpen_univ U.convex (mem_univ x)
      exact (hu x y hy) ▸ hy
    obtain ⟨M,hM⟩ := median_zoom_bound hc hlaw hx hfull ho hb rock hd he hk
    refine median_uniform_slopes (D:=fun r => tangentDomain d r (ball (0:E) 1))
      F U.convex hG hu ht ?_ hk (hM.filter_mono h0)
    intro z
    exact ((tangent_eventually hd' (isCompact_singleton (x:=z)) (ball_mem_nhds (0:E) one_pos)).mono
      (fun _ h => h z (mem_singleton _))).filter_mono h0
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h : ∀ᶠ r in l.map s, ∀ x ∈ K, dist (G x) (medianZoom d u (r^d) x) < ε := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro F hF
    exact Metric.tendstoUniformlyOn_iff.mp (hlim F hF) ε hε
  filter_upwards [ha.eventually self_mem_nhdsWithin,eventually_map.mp h] with i hi hi'
  have heq : s i ^ d = a i := Real.rpow_inv_natCast_pow (show 0 < a i from hi).le hd'.ne'
  rw [heq] at hi'
  exact hi'
end P21481
