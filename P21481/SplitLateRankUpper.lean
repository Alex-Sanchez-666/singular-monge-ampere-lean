import P21481.OriginalAxisEntry
import P21481.SectionFrames
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem split_axis_ratio_zero {f : E → ℝ} {L : ℝ → E ≃ₗ[ℝ] E}
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting f L p k) :
    Tendsto (fun t => (p t).l k / (p t).l 0) atTop (𝓝 0) := by
  obtain ⟨_,_,D,_,ν,hν,he,_⟩ := hs
  have h : Tendsto (fun t : ℝ => D*t^(-ν)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hν).const_mul D
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun t => (div_pos ((p t).pos k) ((p t).pos 0)).le)
    (he.mono fun _ h => h.2.1)

theorem split_late_rank_upper
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hx : X ∈ lateFamily (fun _ => rotatedInputs u) (fun _ => 1)) : longDimension X ≤ k.val := by
  obtain ⟨i,f,t,A,_,ht,hf',hp,hA⟩ := lateFamily_sequence hx
  have ht' : Tendsto t atTop atTop := by simpa using ht
  choose R hR using hf'
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hb : 0 < B := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  choose q hq using fun n => rotate_principal_lengths (p (t n)) (R n).symm
  have hlim : Tendsto (fun n => A n baseHeight) atTop (𝓝 (X baseHeight)) :=
    ((continuous_eval_const baseHeight).tendsto X).comp hA
  have hd : Tendsto (fun n => B*((p (t n)).l k / (p (t n)).l 0)) atTop (𝓝 0) := by
    simpa using ((split_axis_ratio_zero p k hs).comp ht').const_mul B
  obtain ⟨W,_,_,hw,hsub,_⟩ := thin_plane_subsequence hlim
    (fun n => longPlane (q n).w k.val) (fun n => long_plane_rank _ k) hd (by
      intro n
      rw [(hp n).2.2.2,show baseHeight.val = 1 from rfl,mul_one,hR n,← hq n]
      have hpre := rotating_preimage u.f (R n) (L (t n)) (t n)
      have hi := (hf _ (hp n).1).1
      have ho := (hf _ (hp n).1).2
      rw [← hpre] at hi ho
      have hc := u.convex.comp_linearMap (R n).toLinearEquiv.toLinearMap
      rw [preimage_univ] at hc
      have hbd := (sectionAt_isCompact one_pos (hp n).1.le (subset_univ _)
        ((hc.continuousOn isOpen_univ).mono (subset_univ _))).isBounded
      exact normalized_section_thin (q n) k hbd hb hi ho)
  rw [longDimension,(late_span_at_one hx).2]
  exact (Submodule.finrank_mono hsub).trans_eq hw

end P21481
