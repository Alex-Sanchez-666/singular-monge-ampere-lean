import P21481.SplitLateRankLower
import P21481.SplitLateRankUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem split_chart_plane
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hp : ∀ n, PhysicalChart u.f (t n) (A n)) (hA : Tendsto A atTop (𝓝 X)) :
    Submodule.span ℝ (sectionDomain X) = V := by
  have hx : X ∈ lateFamily (fun _ => rotatedInputs u) (fun _ => 1) :=
    lateFamily_of_sequence (i:=id) tendsto_id (t:=t) (by simpa using ht)
      (fun _ => ⟨LinearIsometryEquiv.refl ℝ E,rfl⟩) hp hA
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hb : 0 < B := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  have hlim : Tendsto (fun n => A n baseHeight) atTop (𝓝 (X baseHeight)) :=
    ((continuous_eval_const baseHeight).tendsto X).comp hA
  have hd : Tendsto (fun n => B*((p (t n)).l k / (p (t n)).l 0)) atTop (𝓝 0) := by
    simpa using ((split_axis_ratio_zero p k hs).comp ht).const_mul B
  obtain ⟨W,φ,hφ,hw,hsub,hproj⟩ := thin_plane_subsequence hlim
    (fun n => longPlane (p (t n)).w k.val) (fun n => long_plane_rank _ k) hd (by
      intro n
      rw [(hp n).2.2.2,show baseHeight.val = 1 from rfl,mul_one]
      have hbd := (sectionAt_isCompact one_pos (hp n).1.le (subset_univ _)
        ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))).isBounded
      exact normalized_section_thin (p (t n)) k hbd hb (hf _ (hp n).1).1 (hf _ (hp n).1).2)
  have he : W.starProjection = V.starProjection :=
    tendsto_nhds_unique hproj ((hv.comp ht).comp hφ.tendsto_atTop)
  have heq : W = V := by
    ext x
    rw [← W.starProjection_eq_self_iff,he,V.starProjection_eq_self_iff]
  rw [← heq]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [(late_span_at_one hx).2]
    exact hsub
  rw [hw]
  exact le_antisymm (split_late_rank_upper u L a hf p k hs hx)
    (split_late_rank_lower u L a hf p k hs hx)

end P21481
