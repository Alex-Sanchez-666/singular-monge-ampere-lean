import P21481.RoundCrossingsEqual
import P21481.LongEllipsoidRatio
import P21481.EntireOfTunedSections
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem tune_by_crossing_continuity (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    (V : Submodule ℝ E) {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ)
    (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1)
    (hc : ∀ R : ℝ, 1 ≤ R → ∀ (u : ℝ → E → ℝ) (H r : ℝ → ℝ) (z : E), ‖z‖ = 1 →
      (∀ L ≥ R, FastDomain μ V (blockEllipsoid V R L) (u L) (H L) ∧
        1 < H L ∧ UnitCrossing (blockEllipsoid V R L) (u L) z (r L)) →
      ContinuousOn r (Ici R)) (M : ℝ) :
    ∃ (D : Set E) (F : E → ℝ) (H r : ℝ),
      M < H ∧ FastDomain μ V D F H ∧ UnitCrossing D F e r ∧ UnitCrossing D F g (2*r) := by
  obtain ⟨A,hA⟩ := long_ellipsoid_height μ (max M 1)
  let R := max A 1
  have hr : 1 ≤ R := le_max_right _ _
  have hpos := zero_lt_one.trans_le hr
  choose u H hf using fun L : ℝ => ellipsoid_fast_domain μ hd hp V hpos (le_max_left R L)
  have hhigh (L : ℝ) : max M 1 < H L :=
    hA V g hg hg' R _ hr (le_max_left R L) ((le_max_left A 1).trans
      (le_max_left R L)) _ _ (hf L)
  have hh (L : ℝ) := (le_max_right M 1).trans_lt (hhigh L)
  choose r hx using fun L => ((hf L).crossing (hh L) he').exists
  choose s hy using fun L => ((hf L).crossing (hh L) hg').exists
  have data (L : ℝ) (hl : R ≤ L) :
      FastDomain μ V (blockEllipsoid V R L) (u L) (H L) ∧
      UnitCrossing (blockEllipsoid V R L) (u L) e (r L) ∧
      UnitCrossing (blockEllipsoid V R L) (u L) g (s L) := by
    simpa only [max_eq_right hl] using And.intro (hf L) (And.intro (hx L) (hy L))
  have cr := hc R hr u H r e he' (fun L hl =>
    ⟨(data L hl).1,hh L,(data L hl).2.1⟩)
  have cs := hc R hr u H s g hg' (fun L hl =>
    ⟨(data L hl).1,hh L,(data L hl).2.2⟩)
  obtain ⟨B,hB⟩ := long_ellipsoid_ratio μ V he hg he' hg' hr
  let T := max R B
  have ht : R ≤ T := le_max_left _ _
  obtain ⟨f0,x0,y0⟩ := data R le_rfl
  have hstart := round_crossings_equal hp hpos f0 he' hg' x0 y0
  obtain ⟨ft,xt,yt⟩ := data T ht
  have hend := (hB T ht (le_max_right _ _) _ _ ft).2 _ _ xt yt
  have hcont : ContinuousOn (fun L => s L - 2*r L) (Icc R T) :=
    (cs.sub (continuousOn_const.mul cr)).mono Icc_subset_Ici_self
  obtain ⟨L,hL,h⟩ := intermediate_value_Icc ht hcont
    (show (0:ℝ) ∈ Icc (s R - 2*r R) (s T - 2*r T) from
      ⟨by linarith [x0.pos],by linarith⟩)
  obtain ⟨f,x,y⟩ := data L hL.1
  refine ⟨_,_,_,_,(le_max_left M 1).trans_lt (hhigh L),f,x,?_⟩
  rwa [← sub_eq_zero.mp (show s L - 2*r L = 0 from h)]

end P21481
