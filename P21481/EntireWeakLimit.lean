import P21481.LocalAlexandrovLimit
import P21481.EntireMeasureProof
import P21481.BallAlexandrovStability
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem local_mass_restriction {ν : Measure E} {D : Set E} (hd : MeasurableSet D)
    (h : ∀ A, MeasurableSet A → A ⊆ D → ν A = μ A) :
    ν.restrict D = μ.restrict D := by
  ext A ha
  rw [Measure.restrict_apply ha,Measure.restrict_apply ha]
  exact h _ (ha.inter hd) inter_subset_right

/-- Weak continuity of entire Alexandrov measures tested against
continuous nonnegative functions with compact support. -/
theorem alexandrov_weak_continuity_proved : AlexandrovWeakContinuity μ := by
  intro u H σ hu hc ht hm
  obtain ⟨ρ,hρ,he⟩ := entire_alexandrov_measure_proved μ H hc
  refine ⟨ρ,hρ,?_,he⟩
  intro g hg hgs hn
  obtain ⟨r,hr,hs⟩ := (show IsCompact (tsupport g) from hgs).isBounded.exists_pos_norm_le
  let R := r+1
  have hR : 0 < R := by unfold R; positivity
  have hsup : Function.support (fun x => ENNReal.ofReal (g x)) ⊆ ball (0:E) R := by
    intro x hx
    have h : g x ≠ 0 := fun hz => hx (by simp [hz])
    exact mem_ball_zero_iff.mpr ((hs x (subset_closure (show x ∈ Function.support g from h))).trans_lt
      (lt_add_one r))
  obtain ⟨τ,η,hlim,_,_,hη,hτ⟩ := local_alexandrov_limit μ hR (lt_add_one R)
    (subset_univ _) isOpen_univ hu hc ht.tendstoLocallyUniformlyOn
  have eq : η.restrict (ball 0 R) = ρ.restrict (ball 0 R) :=
    local_mass_restriction ρ measurableSet_ball fun A ha ha' => (hη A ha ha').trans (he A ha).symm
  have l := hlim g hg hgs hn
  rw [← setLIntegral_eq_of_support_subset (μ:=η) hsup,eq,
    setLIntegral_eq_of_support_subset hsup] at l
  apply l.congr'
  filter_upwards [hτ] with i hi
  have eq' : (τ i).restrict (ball 0 R) = (σ i).restrict (ball 0 R) :=
    local_mass_restriction (σ i) measurableSet_ball fun A ha ha' =>
      (hi A ha ha').trans (hm i A ha).symm
  rw [← setLIntegral_eq_of_support_subset (μ:=τ i) hsup,eq',
    setLIntegral_eq_of_support_subset hsup]
end P21481
