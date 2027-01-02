import P21481.SectionReplacementLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_frozen_accuracy (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D →
      ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ v : E → ℝ, FrozenSectionModel μ (interiorCut D u x p h) v (f x) →
          ∀ y ∈ interiorCut D u x p h,
          |sectionTilt u p (u x - ⟪p,x⟫ + h) y - v y| ≤ ε*h := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun d : ℝ => H * Real.sqrt d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul H).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨r,hr,hsmall,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds (mul_pos hη ha))).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hs))))).exists
  obtain ⟨δ,hδ,hcut⟩ := section_uniform_cut μ ha hb (show 0 < r from hr) hr' hR
  refine ⟨δ,hδ,?_⟩
  intro z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh' v hv y hy
  obtain ⟨hop,hxS,hd,_,hV,hVM⟩ := hcut z D u f ho hi hout hu hf hm x hx p hp h hh hh'
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  obtain ⟨hval,hmin,_⟩ := interiorCut_minimum hp h
  have herr (w : E) (hw : w ∈ interiorCut D u x p h) : |f w - f x| ≤ η * f x := by
    have hn : ‖w-x‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hd (subset_closure hw))).le
    exact (hmod w hw.1 x hxD).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hH).trans
      (hsmall.le.trans (mul_le_mul_of_nonneg_left (hf x hxD).1 hη.le)))
  have hres := section_relative_error μ hop (isBounded_ball.subset (subset_closure.trans hd))
    ⟨x,hxS⟩ hV hv.2.1 hη.le (min_le_right _ _) hh.le
    (fun w hw => hval.symm.le.trans (hmin w hw.1)) herr hVM hv.2.2.2 y hy
  exact hres.trans (mul_le_mul_of_nonneg_right
    (by linarith [show η ≤ ε/2 from min_le_left _ _]) hh.le)
end P21481
