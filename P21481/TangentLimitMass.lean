import P21481.Comparison
import P21481.TangentBounds
import P21481.SlopeMassLimit
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ} {F : Ultrafilter ℝ} {U : E → ℝ}

theorem tangent_limit_mass [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : 0 < Module.finrank ℝ E)
    (ho : IsOpen D) (h0 : (0:E) ∈ D) (hc : ConvexOn ℝ D u)
    {L : ℝ} (hL : 0 < L)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D u x, ‖p‖ ≤ L*‖x‖^(1/(Module.finrank ℝ E:ℝ)))
    (hma : ComparableMA μ D u) (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (ht : ∀ z, Tendsto (fun r => tangentScale (Module.finrank ℝ E) r u z)
      (F : Filter ℝ) (𝓝 (U z))) :
    ∃ m : ℝ, 0 < m ∧ ∀ A : Set E, IsCompact A →
      ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage univ U A) := by
  obtain ⟨m,_,R,hm,_,hR,_,H⟩ := hma
  refine ⟨m,hm,?_⟩
  intro A hk
  obtain ⟨M,_,hb⟩ := tangent_local_bounds hd ho h0 hc hL hs hk
  refine slope_mass_ultralimit F μ ht ?_ hk (hb.filter_mono hF) ?_
  · intro z
    exact ((tangent_eventually hd (isCompact_singleton (x:=z)) (ho.mem_nhds h0)).mono
      (fun _ h => h z (mem_singleton _))).filter_mono hF
  apply Eventually.filter_mono hF
  filter_upwards [self_mem_nhdsWithin,tangent_eventually hd hk (ball_mem_nhds (0:E) hR)]
    with r hr hsub
  apply tangent_mass_lower μ (show 0 < r from hr) hk.measurableSet
  refine (H _ ?_ (hk.image (continuous_const.smul continuous_id : Continuous (fun x : E => (r^Module.finrank ℝ E) • x))).measurableSet).1
  rintro _ ⟨x,hx,rfl⟩
  exact hsub x hx
end P21481
