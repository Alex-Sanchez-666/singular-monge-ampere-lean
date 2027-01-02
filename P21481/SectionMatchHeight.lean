import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_match_height {θ c : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hθ : 0 < θ) (ht : θ < 1) (N : ℕ) :
    ∀ᶠ y : ℝ in 𝓝 0, 0 < y → ∃ i : ℕ, N ≤ i ∧
      y < c * Real.sqrt (h * θ^i) ∧ c^2*θ*(h*θ^i) ≤ y^2 := by
  have hlim : Tendsto (fun i : ℕ => c^2*(h*θ^i)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le ht).const_mul h).const_mul (c^2)
  filter_upwards [gt_mem_nhds (by positivity : 0 < c * Real.sqrt (h*θ^N))] with y hy
  intro hy'
  have hy2 := pow_lt_pow_left₀ (show y < c * Real.sqrt (h*θ^N) from hy) hy'.le
    (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hy2
  have hex : ∃ j : ℕ, N ≤ j ∧ c^2*(h*θ^j) ≤ y^2 :=
    ((eventually_ge_atTop N).and (hlim.eventually (ge_mem_nhds (sq_pos_of_pos hy')))).exists
  obtain ⟨hn,hb⟩ := Nat.find_spec hex
  have hlt : N < Nat.find hex := lt_of_le_of_ne hn (by
    intro he; rw [← he] at hb; exact (not_le.mpr hy2) hb)
  let i := Nat.find hex - 1
  have hi : N ≤ i := by unfold i; omega
  have he : Nat.find hex = i+1 := by unfold i; omega
  have hhigh : y^2 < c^2*(h*θ^i) := lt_of_not_ge fun hle =>
    (Nat.find_min hex (show i < Nat.find hex by omega)) ⟨hi,hle⟩
  refine ⟨i,hi,?_,?_⟩
  · have hsq : y^2 < (c * Real.sqrt (h*θ^i))^2 := by
      rwa [mul_pow,Real.sq_sqrt (by positivity)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  rw [he,pow_succ θ i] at hb
  linarith
end P21481
