import P21481.LongEllipsoidHeight
import P21481.IteratedLevelExpansion
import P21481.UniformCrossingBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem long_ellipsoid_ratio (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ)
    (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1) {R : ℝ} (hr : 1 ≤ R) :
    ∃ A : ℝ, ∀ L ≥ R, A ≤ L → ∀ u H, FastDomain μ V (blockEllipsoid V R L) u H →
      1 < H ∧ ∀ r s, UnitCrossing (blockEllipsoid V R L) u e r →
        UnitCrossing (blockEllipsoid V R L) u g s → 2*r < s := by
  obtain ⟨a,ha,_,_,hbound⟩ := uniform_crossing_bounds μ
  obtain ⟨b,hb,h⟩ := iterated_level_expansion μ
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/(a/2)) hb
  obtain ⟨A,hA⟩ := long_ellipsoid_height μ ((2:ℝ)^j)
  refine ⟨A,?_⟩
  intro L hl hL u H f
  have hh := hA V g hg hg' R L hr hl hL u H f
  have hH : 1 < H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans_lt hh
  refine ⟨hH,?_⟩
  intro r s h1 h2
  by_contra! hs
  have hlow := ((hbound V _ _ _ f hH e he g hg he' hg' r s h1 h2).2.2 hs).1
  have hm := (h V _ _ _ f _ h1.mem h1.level.le j hh.le).1
  have hlt := block_first_radius V (zero_lt_one.trans_le hr) hl
    (V.smul_mem _ (V.smul_mem r he)) hm
  have hb' := zero_lt_one.trans hb
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (pow_pos hb' j).le,
    Real.norm_of_nonneg h1.pos.le,he',mul_one] at hlt
  exact ((div_lt_iff₀ (half_pos ha)).mp hj).not_ge
    ((mul_le_mul_of_nonneg_left hlow (pow_pos hb' j).le).trans hlt.le)

end P21481
