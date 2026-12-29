import P21481.TailSmall

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem tube_fraction (hd : Module.finrank ℝ E = d) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ENNReal.ofReal (1/2) * singularRadialMeasure μ (T '' ball (0:E) 1) ≤
        singularRadialMeasure μ (T '' (ball (0:E) 1 \ shortTail (q.p n).v q.k b)) := by
  filter_upwards [tail_small μ q hd hb (by norm_num : (0:ℝ) < 1/2)] with n hn
  intro T hp
  let ν := singularRadialMeasure μ
  let G := shortTail (q.p n).v q.k b
  let B := ball (0:E) 1
  have hf : ν (T '' B) ≠ ∞ := by
    have hk := (isCompact_closedBall (0:E) 1).image T.continuous_of_finiteDimensional
    obtain ⟨R,hR,h⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
    apply ne_of_lt
    apply (measure_mono ((image_mono ball_subset_closedBall).trans h)).trans_lt
    unfold ν
    rw [singularRadialMeasure_closedBall μ hR]
    exact ENNReal.ofReal_lt_top
  have hsub : T '' B ⊆ T '' G ∪ T '' (B \ G) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : x ∈ G
    · exact Or.inl ⟨x,h,rfl⟩
    exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  have h : ν (T '' B) ≤ ENNReal.ofReal (1/2) * ν (T '' B) + ν (T '' (B \ G)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (hn T hp) le_rfl))
  have hg : ν (T '' (B \ G)) ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono (image_mono sdiff_subset))
  have he := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) hg,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)] at he
  change ENNReal.ofReal (1/2) * ν (T '' B) ≤ ν (T '' (B \ G))
  apply (ENNReal.toReal_le_toReal (by finiteness) hg).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  linarith
end P21481
