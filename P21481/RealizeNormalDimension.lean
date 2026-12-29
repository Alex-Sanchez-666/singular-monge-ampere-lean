import P21481.BallRealization
import P21481.RayRealization
import P21481.PrescribedCone
import P21481.ConeFrame
import P21481.BallCurvature
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Existence clause of the range theorem, including the ball and ray cases. -/
theorem realize_normal_dimension (j : ℕ) (hd : 2*j < Module.finrank ℝ E - 1) :
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧ RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧
      Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧
      (∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient (supportConjugate X H) 0))) = j := by
  obtain ⟨V,e,hn,he,ho⟩ := cone_frame (E:=E) (n:=j-1) (by omega)
  by_cases hz : j = 0
  · subst j
    obtain ⟨h,hop,hb,hs,hp,⟨c,hc,hv⟩,hm,_⟩ :=
      ball_realization μ (n:=Module.finrank ℝ E - 1) (by omega)
    refine ⟨_,_,_,_,c,c,hc,le_rfl,h,hop,convex_ball _ _,hb,hs,hp.of_le le_top,?_,hm⟩
    intro y hy
    exact ⟨(hv y hy).ge,(hv y hy).le⟩
  by_cases hr : j = 1
  · subst j
    obtain ⟨h,hop,hcv,hb,hs,hp,⟨c,C,hc,hle,hv⟩,_,hm,_⟩ :=
      ray_realization μ (a:=Module.finrank ℝ E - 3) (by omega) (by omega) he
    exact ⟨_,_,_,_,c,C,hc,hle,h,hop,hcv,hb,hs,hp.of_le le_top,hv,hm⟩
  obtain ⟨X,H,F,p,c,C,hc,hle,h,hop,hcv,hb,hs,hp,hv,_,_,hm,_⟩ :=
    cone_shape μ (V:=V) (W:=ball (0:V) 1) (by omega) (by omega) he ho
      isOpen_ball isBounded_ball (convex_ball _ _) (mem_ball_self one_pos)
      (Or.inr ball_positive_curvature)
  exact ⟨X,H,F,p,c,C,hc,hle,h,hop,hcv,hb,hs,hp,hv,hm.trans (by omega)⟩
end P21481
