import P21481.EntireWeakLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Pass from strictly smaller balls to the open ball by monotone exhaustion. -/
theorem exhaust_ball_mass {R : ℝ} (hr : 0 < R) {ν : Measure E}
    (hm : ∀ r : ℝ, 0 < r → r < R → ∀ A, MeasurableSet A → A ⊆ ball (0:E) r →
      ν A = μ (slopeImage (ball 0 R) f A))
    {A : Set E} (ha : MeasurableSet A) (hs : A ⊆ ball (0:E) R) :
    ν A = μ (slopeImage (ball 0 R) f A) := by
  obtain ⟨v,hv,hl,ht⟩ := exists_seq_strictMono_tendsto R
  let r := fun i => max (R/2) (v i)
  let B := fun i => A ∩ ball (0:E) (r i)
  have hb : Monotone B := fun _ _ h =>
    fun _ hx => ⟨hx.1,ball_subset_ball (max_le_max le_rfl (hv.monotone h)) hx.2⟩
  have he : A = ⋃ i, B i := by
    apply Subset.antisymm _ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i,hi⟩ := (ht.eventually (Ioi_mem_nhds (mem_ball.mp (hs hx)))).exists
    exact mem_iUnion.mpr ⟨i,hx,mem_ball.mpr (lt_of_lt_of_le hi (le_max_right _ _))⟩
  let Y := fun i => slopeImage (ball 0 R) f (B i)
  have hy : Monotone Y := by
    intro i j hij y
    rintro ⟨x,hx,hp⟩
    exact ⟨x,hb hij hx,hp⟩
  have he' : slopeImage (ball 0 R) f A = ⋃ i, Y i := by
    ext y
    constructor
    · rintro ⟨x,hx,hp⟩
      rw [he] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,x,hi,hp⟩
    intro h
    obtain ⟨i,x,hx,hp⟩ := mem_iUnion.mp h
    exact ⟨x,hx.1,hp⟩
  rw [he',he,hb.measure_iUnion,hy.measure_iUnion]
  exact iSup_congr fun i => hm (r i) (lt_max_of_lt_left (half_pos hr))
    (max_lt (half_lt_self hr) (hl i)) (B i) (ha.inter measurableSet_ball) inter_subset_right

theorem ball_alexandrov_stability_proved : BallAlexandrovStability μ := by
  intro R hR u H ν hu hc ht hm A ha hs
  apply exhaust_ball_mass μ hR _ ha hs
  intro r hr hrR
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  obtain ⟨τ,η,hlim,hηfin,hτfin,hη,hτ⟩ := local_alexandrov_limit μ hr hrs
    (closedBall_subset_ball hsR) isOpen_ball hu hc ht
  have eq : ∀ᶠ i in atTop, (τ i).restrict (ball 0 r) = ν.restrict (ball 0 r) := by
    filter_upwards [hτ] with i hi
    apply local_mass_restriction ν measurableSet_ball
    intro B hb hb'
    exact (hi B hb hb').trans (hm i B hb (hb'.trans (ball_subset_ball hrR.le))).symm
  obtain ⟨j,hj⟩ := eq.exists
  have := hτfin j
  have const : CompactTestLimit (fun _ => τ j) (τ j) :=
    fun _ _ _ _ => tendsto_const_nhds
  have h₁ := hlim.local_le const (show IsOpen (ball (0:E) r) from isOpen_ball)
    (fun _ hx => ⟨_,isOpen_ball.mem_nhds hx,eq.mono fun _ h => h.trans hj.symm⟩)
  have h₂ := const.local_le hlim (show IsOpen (ball (0:E) r) from isOpen_ball)
    (fun _ hx => ⟨_,isOpen_ball.mem_nhds hx,eq.mono fun _ h => hj.trans h.symm⟩)
  intro B hb hb'
  have aux (ρ : Measure E) : ρ.restrict (ball 0 r) B = ρ B := by
    rw [Measure.restrict_apply hb,inter_eq_self_of_subset_left hb']
  have h₃ := h₁ B
  have h₄ := h₂ B
  rw [aux] at h₃
  rw [aux] at h₄
  rw [← aux ν,← hj,aux,le_antisymm h₄ h₃,hη B hb hb']
end P21481
