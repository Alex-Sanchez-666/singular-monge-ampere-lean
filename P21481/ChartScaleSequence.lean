import P21481.ChartSmallBound
import P21481.DiameterContinuity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem chart_scale_sequence {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (hd : ∀ t > (0:ℝ), 0 < diam (sectionAt univ f t))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      ∀ᶠ n in atTop, t n / diam (sectionAt univ f (t n)) = R n := by
  let d := fun t => diam (sectionAt univ f t)
  have hcomp (t) (ht : 0 < t) := sectionAt_isCompact (u:=f) one_pos ht.le (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hcont : ContinuousOn (fun t => t / d t) (Ioi (0:ℝ)) :=
    continuousOn_id.div (section_diam_continuous (fun x _ => hn x) hcomp)
      (fun t ht => (hd t ht).ne')
  have h1 := hd 1 one_pos
  have ex (B : ℝ) (hb : 1/d 1 ≤ B) : ∃ t ≥ (1:ℝ), t/d t = B := by
    have hB := (one_div_pos.mpr h1).trans_le hb
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) (4*B)).bddAbove_image
      ((hc.continuousOn isOpen_univ).mono (subset_univ _))
    let t := max M 1
    have ht : 1 ≤ t := le_max_right _ _
    have ht' := zero_lt_one.trans_le ht
    have h (y) (hy : y ∈ sectionAt univ f t) : ‖y‖ ≤ (t+t)/(4*B) :=
      sectionAt_norm_le (by positivity) ht'.le ht'.le (subset_univ _)
        (fun z hz => (hM (mem_image_of_mem f hz)).trans (le_max_left _ _)) hy
    have hu : B ≤ t/d t := by
      rw [le_div_iff₀ (hd t ht'),mul_comm,← le_div_iff₀ hB]
      apply diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (h x hx) (h y hy)).trans_eq (by ring))
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht
      (hcont.mono (fun _ h => zero_lt_one.trans_le h.1)) (show B ∈ Icc (1/d 1) (t/d t) from ⟨hb,hu⟩)
    exact ⟨s,hs.1,he⟩
  choose t ht he using fun n => ex (max (1/d 1) (R n)) (le_max_left _ _)
  refine ⟨t,fun n => zero_lt_one.trans_le (ht n),?_,?_⟩
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hR.eventually (eventually_ge_atTop (max 0 b / d 1))] with n hn'
    have hm : d 1 ≤ d (t n) := diam_mono (sectionAt_mono (ht n))
      (hcomp _ (zero_lt_one.trans_le (ht n))).isBounded
    have hi := hn'.trans ((le_max_right _ _).trans_eq (he n).symm)
    apply (le_max_right 0 b).trans
    exact (div_le_div_iff_of_pos_right h1).mp (hi.trans (div_le_div_of_nonneg_left
      (zero_le_one.trans (ht n)) h1 hm))
  filter_upwards [hR.eventually (eventually_ge_atTop (1/d 1))] with n h
  exact (he n).trans (max_eq_right h)

end P21481
