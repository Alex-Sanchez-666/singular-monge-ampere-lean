import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem chart_diameter_limit {f : ℕ → E → ℝ} {t : ℕ → ℝ}
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hp : ∀ n, PhysicalChart (f n) (t n) (A n)) (ha : Tendsto A atTop (𝓝 X))
    (v : Ioi (0:ℝ)) :
    Tendsto (fun n => diam (sectionAt univ (f n) (v.val*t n)) /
      diam (sectionAt univ (f n) (t n))) atTop (𝓝 (diam (X v : Set E))) := by
  have hu : Tendsto (fun n => A n v) atTop (𝓝 (X v)) :=
    ((continuous_eval_const v).tendsto X).comp ha
  refine ((compact_diam_continuous.tendsto _).comp hu).congr fun n => ?_
  change diam (A n v : Set E) = _
  have hd := (hp n).2.2.1 _ (hp n).1
  rw [(hp n).2.2.2 v,diam_smul₀,Real.norm_of_nonneg (inv_pos.mpr hd).le,
    div_eq_inv_mul,mul_comm (v.val) (t n)]

end P21481
