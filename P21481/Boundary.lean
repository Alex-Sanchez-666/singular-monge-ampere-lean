import P21481.Packing
import P21481.Sections
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def boundarySlopes (D : Set E) (u : E → ℝ) (t : ℝ) : Set E :=
  {w | w ∈ sectionAt D u t ∧ ∃ x ∈ D, ‖x‖ = 1 ∧ w ∈ slopes D u x}

theorem boundary_exit {D : Set E} {u : E → ℝ} {t : ℝ} {x w e : E}
    (h0 : (0:E) ∈ D) (hu : u 0 = 0) (ht : 0 < t)
    (hs : w ∈ sectionAt D u t) (hx : x ∈ D) (hw : w ∈ slopes D u x)
    (he : 1/2 < ⟪e,x⟫) : w ∈ exitLayer (sectionAt D u t) ((2*t) • e) := by
  refine ⟨hs,?_⟩
  intro h
  have h1 : ⟪w+(2*t) • e,x⟫ - u x ≤ t := h x hx
  have h2 := hw 0 h0
  rw [zero_sub, inner_neg_right, hu] at h2
  rw [inner_add_left, real_inner_smul_left] at h1
  nlinarith

variable [FiniteDimensional ℝ E]

theorem finite_caps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ F : Finset (sphere (0:E) 1), ∀ x : E, ‖x‖ = 1 →
      ∃ e ∈ F, 1/2 < ⟪(e:E),x⟫ := by
  let U (e : sphere (0:E) 1) := {x : E | 1/2 < ⟪(e:E),x⟫}
  have ho : ∀ e, IsOpen (U e) :=
    fun _ => isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hc : sphere (0:E) 1 ⊆ ⋃ e, U e := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change 1/2 < ⟪x,x⟫
    rw [mem_sphere, dist_zero_right] at hx
    rw [real_inner_self_eq_norm_sq,hx]
    norm_num
  obtain ⟨F,hF⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover U ho hc
  refine ⟨F, ?_⟩
  intro x hx
  obtain ⟨e,he,hh⟩ := mem_iUnion₂.mp (hF (by simpa using hx : x ∈ sphere (0:E) 1))
  exact ⟨e,he,hh⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Uniform O(t) bound for boundary ranks in the singleton proof. -/
theorem boundary_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {u : E → ℝ} (h0 : (0:E) ∈ D) (hu : u 0 = 0)
    (hb : Bornology.IsBounded (sectionAt D u 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1, μ.real (boundarySlopes D u t) ≤ C*t := by
  obtain ⟨F,hF⟩ := finite_caps E
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall 0).mp hb
  let B := closedBall (0:E) (R+2)
  refine ⟨F.card * μ.real B, by positivity, ?_⟩
  intro t ht
  let K := sectionAt D u t
  let f (e : sphere (0:E) 1) := exitLayer K ((2*t) • (e:E))
  have hsub : boundarySlopes D u t ⊆ ⋃ e ∈ F, f e := by
    rintro w ⟨hw,x,hx,hn,hs⟩
    obtain ⟨e,he,hh⟩ := hF x hn
    exact mem_iUnion₂.mpr ⟨e,he,boundary_exit h0 hu ht.1 hw hx hs hh⟩
  have hk : K ⊆ closedBall 0 R := (sectionAt_mono ht.2).trans hR
  have hfin : μ (⋃ e ∈ F, f e) ≠ ⊤ := by
    have hi : (⋃ e ∈ F, f e) ⊆ closedBall 0 R :=
      iUnion₂_subset fun _ _ _ h => hk h.1
    exact (measure_mono hi |>.trans_lt measure_closedBall_lt_top).ne
  refine (measureReal_mono hsub hfin).trans ((measureReal_biUnion_finset_le (μ := μ) F f).trans ?_)
  calc
    _ ≤ ∑ _e ∈ F, t * μ.real B := by
      apply Finset.sum_le_sum
      intro e _
      apply exit_volume μ (sectionAt_convex D u t) (sectionAt_isClosed D u t).measurableSet hk ht.1
      have he : ‖(e:E)‖ = 1 := by simp
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by have := ht.1; positivity)]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
end P21481
