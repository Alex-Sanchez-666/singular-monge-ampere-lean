import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projection_limit_range {V : ℕ → Submodule ℝ E} {P : E →L[ℝ] E}
    (hp : Tendsto (fun n => (V n).starProjection) atTop (𝓝 P)) :
    P = (LinearMap.range P.toLinearMap).starProjection := by
  have app {f : ℕ → E} {z : E} (h : Tendsto f atTop (𝓝 z)) :
      Tendsto (fun n => (V n).starProjection (f n)) atTop (𝓝 (P z)) := by
    have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact (hc.tendsto _).comp (hp.prodMk_nhds h)
  have he (x : E) : P (P x) = P x := by
    have h := app (app (tendsto_const_nhds (x:=x)))
    refine tendsto_nhds_unique h ((app (tendsto_const_nhds (x:=x))).congr fun n => ?_)
    exact ((V n).starProjection_eq_self_iff.mpr ((V n).starProjection_apply_mem x)).symm
  have hs (x y : E) : ⟪P x,y⟫ = ⟪x,P y⟫ := by
    refine tendsto_nhds_unique ((app tendsto_const_nhds).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (app tendsto_const_nhds)).congr fun n => ?_)
    exact ((V n).inner_starProjection_left_eq_right x y).symm
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨x,rfl⟩
  rintro _ ⟨y,rfl⟩
  change ⟪x - P x,P y⟫ = 0
  rw [inner_sub_left,← hs x y,← hs (P x) y,he,sub_self]

end P21481
