import P21481.SectionNormalization
import P21481.SectionChartVolume
import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_volume_depth [Nontrivial E] (ha : 0 < a) (b : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → Bornology.IsBounded D →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ D, (∀ y ∈ D, u x ≤ u y) → 0 < -u x →
        let d := (Module.finrank ℝ E:ℝ)
        c * (-u x) ^ (d/2) ≤ μ.real D ∧ μ.real D ≤ C * (-u x) ^ (d/2) := by
  obtain ⟨m,M,δ,hm,hM,_,hn⟩ := section_normalization μ ha b
  let d := (Module.finrank ℝ E:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E))
  let V := μ.real (ball (0:E) 1)
  let W := μ.real (ball (0:E) (d+1))
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_ne_top
  have hw : 0 < W := ENNReal.toReal_pos
    (measure_ball_pos μ 0 (by positivity : 0 < d+1)).ne' measure_ball_ne_top
  refine ⟨V/M^(d/2),W/m^(d/2),by positivity,by positivity,?_⟩
  intro S v g ho hb hu hf he y hy hmin hh
  obtain ⟨L,c,_,hi,hout,_,hl,hh',_⟩ := hn S v g ho hb hu hf he y hy hmin
  have hs : cutChart L c '' S ⊆ ball 0 (d+1) :=
    hout.trans (closedBall_subset_ball (by unfold d; linarith))
  have hfin : μ (cutChart L c '' S) ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hs)
  exact section_volume_ratio (Real.rpow_pos_of_pos hm (d/2)) (Real.rpow_pos_of_pos hM (d/2))
    measureReal_nonneg (Real.rpow_nonneg hh.le _)
    (Real.rpow_le_rpow hm.le hl (by positivity : 0 ≤ d/2))
    (Real.rpow_le_rpow (hm.le.trans hl) hh' (by positivity : 0 ≤ d/2))
    (measureReal_mono hi hfin) (measureReal_mono hs measure_ball_ne_top)
    (section_chart_height_volume μ L c S hh)
end P21481
