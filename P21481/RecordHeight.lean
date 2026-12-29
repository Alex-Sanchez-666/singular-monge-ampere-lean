import P21481.Sections
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open Set Metric Filter Topology
open scoped Pointwise
namespace P21481

/-- Record heights for a continuous function unbounded above on (0,T]. -/
theorem record_heights {f : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn f (Ioc 0 T))
    (hu : ∀ M : ℝ, ∃ t ∈ Ioc 0 T, M < f t) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ (∀ n, t n ∈ Ioc 0 T) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n => f (t n)) atTop atTop ∧
      ∀ n, ∀ s ∈ Icc (t n) T, f s ≤ f (t n) := by
  let S := {t ∈ Ioc 0 T | ∀ s ∈ Icc t T, f s ≤ f t}
  have hrec (M : ℝ) : ∃ y ∈ S, M < f y := by
    obtain ⟨x,hx,hM⟩ := hu M
    have hsub : Icc x T ⊆ Ioc 0 T := fun _ hz => ⟨hx.1.trans_le hz.1,hz.2⟩
    obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.2) (hc.mono hsub)
    exact ⟨y,⟨hsub hy,fun s hs => h ⟨hy.1.trans hs.1,hs.2⟩⟩,
      hM.trans_le (h (left_mem_Icc.mpr hx.2))⟩
  obtain ⟨z,hz,_⟩ := hrec 0
  have hgl : IsGLB S 0 := by
    refine ⟨fun x hx => hx.1.1.le,?_⟩
    intro b hb
    by_contra! hp
    have hsub : Icc b T ⊆ Ioc 0 T := fun _ hx => ⟨hp.trans_le hx.1,hx.2⟩
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hc.mono hsub)
    obtain ⟨y,hy,hyC⟩ := hrec C
    exact hyC.not_ge (hC (mem_image_of_mem f ⟨hb hy,hy.1.2⟩))
  obtain ⟨t,ha,_,ht,hs⟩ := hgl.exists_seq_strictAnti_tendsto_of_notMem
    (fun hx => lt_irrefl _ hx.1.1) ⟨z,hz⟩
  refine ⟨t,ha,fun n => (hs n).1,ht,?_,fun n => (hs n).2⟩
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨x,hx,hM⟩ := hu M
  filter_upwards [ht.eventually (gt_mem_nhds hx.1)] with n hn
  exact hM.le.trans ((hs n).2 x ⟨le_of_lt hn,hx.2⟩)
end P21481
