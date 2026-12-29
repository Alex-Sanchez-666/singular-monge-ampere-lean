import P21481.InteriorLocalization
import Mathlib.Analysis.Convex.Topology

open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- One-sided localization (lem:exposed). D is the effective domain.
No value of v outside D enters either convexity or the slope image.
The density comparisons are required only on open test sets. -/
theorem one_sided_localization {D U : Set E} {v : E → ℝ} {e : E}
    (hc : ConvexOn ℝ D v) (hn : ∀ x ∈ D, 0 ≤ v x)
    (heD : e ∈ interior D) (he : v e = 0)
    (hother : ∃ z ∈ D, v z = 0 ∧ z ≠ e)
    (ho : IsOpen U) (hU : Convex ℝ U) (hUD : U ⊆ interior D)
    (heU : e ∈ closure U) (hzero : ∃ x ∈ U, v x = 0)
    (hl : ∀ K : Set E, IsCompact K → K ⊆ U → ∃ c > (0:ℝ),
      ∀ A : Set E, IsOpen A → A ⊆ K →
        ENNReal.ofReal c * μ A ≤ μ (slopeImage D v A))
    (hu : ∃ V ∈ nhds e, ∃ C > (0:ℝ), ∀ A : Set E, IsOpen A → A ⊆ V →
      μ (slopeImage D v A) ≤ ENNReal.ofReal C * μ A) :
    ∀ p, ¬ ExposesAt {x ∈ D | v x = 0} e p := by
  intro p hex
  obtain ⟨V,hV,C,hC,hup⟩ := hu
  obtain ⟨R,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hV (isOpen_interior.mem_nhds heD))
  have hD : closedBall e R ⊆ D := hR.trans (inter_subset_right.trans interior_subset)
  have hcont := ((hc.subset interior_subset hc.1.interior).continuousOn
    isOpen_interior).mono (hR.trans inter_subset_right)
  have hz : ∃ z ∈ U, v z = 0 ∧ z ≠ e := by
    obtain ⟨x,hx,hvx⟩ := hzero
    by_cases h : x = e
    · subst x
      obtain ⟨z,hz,hzv,hne⟩ := hother
      obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
      obtain ⟨a,ha,_,_,haz,_,hneg⟩ := zero_segment_near_endpoint hc (interior_subset heD)
        hz hn he hzv (hex z ⟨hz,hzv⟩ hne) hr' one_pos
      exact ⟨a,hb ha,haz,fun h => by simp [h] at hneg⟩
    exact ⟨x,hx,hvx,h⟩
  obtain ⟨z,hz,hzv,hne⟩ := hz
  refine no_exposed_segment μ hc hn hr hD hcont he (interior_subset (hUD hz))
    hzv hne hC ?_ ?_ hex
  · intro A hA hs
    have ha : μ A ≠ ⊤ := ((measure_mono hs).trans_lt measure_closedBall_lt_top).ne
    have h := hup A hA (hs.trans (hR.trans inter_subset_left))
    have hf : ENNReal.ofReal C * μ A ≠ ⊤ := by finiteness
    refine ⟨(h.trans_lt (lt_top_iff_ne_top.mpr hf)).ne,?_⟩
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le]
      using ENNReal.toReal_mono hf h
  · intro a ha haR
    have haU := hU.openSegment_closure_interior_subset_interior heU
      (show z ∈ interior U by rwa [ho.interior_eq]) ha
    have hm : (1/2:ℝ) • (e+a) ∈ interior U := by
      apply hU.openSegment_closure_interior_subset_interior heU haU
      exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num, (smul_add _ _ _).symm⟩
    have hmid := (convex_ball e R) (mem_ball_self hr) haR
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [← smul_add] at hmid
    obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hm) (isOpen_ball.mem_nhds hmid))
    obtain ⟨c,hc0,hlo⟩ := hl _ (isCompact_closedBall _ _) (hs.trans inter_subset_left)
    refine ⟨r,c,hr',hc0,?_⟩
    intro A hA hsub
    have hf : μ (slopeImage D v A) ≠ ⊤ := by
      have hAR := hsub.trans (hs.trans (inter_subset_right.trans ball_subset_closedBall))
      have ha' : μ A ≠ ⊤ := ((measure_mono hAR).trans_lt measure_closedBall_lt_top).ne
      have hbound := hup A hA (hAR.trans (hR.trans inter_subset_left))
      exact (hbound.trans_lt (by finiteness)).ne
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0.le]
      using ENNReal.toReal_mono hf (hlo A hA hsub)
end P21481
