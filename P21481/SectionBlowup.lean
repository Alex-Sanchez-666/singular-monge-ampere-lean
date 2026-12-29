import P21481.BlowupData
import P21481.CriticalHeights
import P21481.UnboundedSection
import P21481.Reduction
open Set Metric Filter Topology MeasureTheory
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Failure of the section bound supplies the common blow-up sequence,
including the uniform shortest-axis condition at the same radius. -/
theorem section_blowup (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (hf : ¬ ∃ A T : ℝ, 0 < A ∧ 0 < T ∧
      ∀ t ∈ Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A*t) :
    ∃ q : SectionBlowup u d, closedBall (0:E) q.R ⊆ D := by
  obtain ⟨R,c,C,δ,hr,hD,_,hC,hδ,hw,H⟩ := john_mass_and_width ho hc hu hn hma
  rw [hd] at hw H
  let K := fun t => sectionAt (closedBall (0:E) R) u t
  have hk (t : ℝ) (ht : 0 < t) : IsCompact (K t) :=
    sectionAt_isCompact hr ht.le (Subset.refl _) ((hc.continuousOn ho).mono hD)
  obtain ⟨t,ha,ht,hz,hg,hm⟩ := critical_heights (fun z hz => hn z (hD hz)) hk
    (unbounded_section_quotient ho hc hu hn hma hf hr hD hδ)
  choose L a h using fun n => H (t n) (ht n)
  let p := fun n => Classical.choice (principal_frame_exists (L n) hd)
  have hdiam (n : ℕ) : 2*(p n).l 0 ≤ diam (K (t n)) ∧
      diam (K (t n)) ≤ 2*d*(p n).l 0 :=
    axis_diameter (L n) (p n).forward (p n).pos (p n).order (hk _ (ht n).1).isBounded
      (h n).2.1 (h n).2.2.1
  let b := μ.real (ball (0:E) (1/2))
  have hb : 0 < b :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' (by finiteness)
  have hbound (n : ℕ) (m : ℝ) (hm : 0 < m) (hl : ∀ i, m ≤ (p n).l i) :
      m^(d+1) ≤ 3*C/b*t n := by
    obtain ⟨T,B,hp,hB,_,_,hmass⟩ := (h n).2.2.2 1 one_pos
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hb).mpr
      (shortest_axis_rate (p n) μ (ht n).1 (div_pos (ht n).1 one_pos) hm hl hp hB hC hmass)
  obtain ⟨φ,r,k,hφ,h0,hs,hlim,hkp,hkd,hlong,hshort,hgap⟩ :=
    proper_axis_split (fun n => (p n).l) (fun n => (p n).pos) (fun n => (p n).order)
      (D:=fun n => diam (K (t n))) (show 0 < 3*C/b by positivity) (fun n => (ht n).1)
      (fun n => (mul_pos zero_lt_two ((p n).pos 0)).trans_le (hdiam n).1)
      (fun n => (hdiam n).2) hbound hg
  refine ⟨⟨R,hr,δ,hδ,t ∘ φ,ha.comp_strictMono hφ,fun n => ht (φ n),
    hz.comp hφ.tendsto_atTop,hg.comp hφ.tendsto_atTop,fun n => hm (φ n),
    L ∘ φ,fun n => p (φ n),a ∘ φ,fun n => (h (φ n)).1,fun n => (h (φ n)).2.1,
    fun n => (h (φ n)).2.2.1,fun n => (hdiam (φ n)).1,fun n => (hdiam (φ n)).2,
    ?_,k,hkp,hkd,r,h0,hs,hlim,hlong,hshort,hgap⟩,hD⟩
  intro W hW
  obtain ⟨η,hη,hwidth⟩ := hw W hW
  filter_upwards [(hz.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hη)] with n hn'
  intro i
  have he := hwidth (t (φ n)) ⟨(ht (φ n)).1,le_of_lt hn'⟩ (L (φ n)) (a (φ n))
    (h (φ n)).2.2.1 ((p (φ n)).w i) ((p (φ n)).w.norm_eq_one i)
  rw [(p (φ n)).backward,norm_smul,Real.norm_of_nonneg ((p (φ n)).pos i).le,
    (p (φ n)).v.norm_eq_one,mul_one] at he
  exact he
end P21481
