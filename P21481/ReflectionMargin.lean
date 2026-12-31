import P21481.ReflectionIncrementLower
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem reflection_margin {F : E → ℝ} (hc : ConvexOn ℝ univ F)
    {O : Set E} (ho : IsOpen O) {e : E} (he : e ∈ O) (hen : ‖e‖ = 1)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {S : E ≃ₗᵢ[ℝ] E} (hS : ∀ x, S x = x - (2*⟪e,x⟫) • e) :
    ∃ M : ℝ, (∀ x : E, ‖x‖ ≤ 1 → F x ≤ M) ∧
      ∀ δ > (0:ℝ), ∀ c : ℝ, ∀ x : E, ‖x‖ < 1 → 0 < ⟪e,x⟫ →
        F x < (1+δ)*F (S x) + c*⟪e,x⟫ - δ*M →
        ∀ p ∈ slopes univ F (S x), (1+δ) • S p + c • e - p ∈ closure O := by
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) 1).bddAbove_image hf.continuousOn
  have hF (x : E) (hx : ‖x‖ ≤ 1) : F x ≤ A := hA ⟨x,by simpa using hx,rfl⟩
  have hk := isCompact_slopeRegion_of_lt (by norm_num : (1:ℝ) < 2)
    (subset_univ _) hf.continuousOn
  obtain ⟨B,hB,hbound⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho e he
  let M := A + B/r
  have hbr := div_pos hB hr
  refine ⟨M,fun x hx => (hF _ hx).trans (le_add_of_nonneg_right hbr.le),?_⟩
  intro δ hδ c x hx ht hv p hp
  have hx' : ‖S x‖ ≤ 1 := by simpa using hx.le
  have hp' : ‖p‖ ≤ B := hbound _ ⟨S x,hx',hp⟩
  have hl := reflection_increment_lower (hS x) hp hv
  have hlow : δ*(B/r) < ⟪e,x⟫*(c-2*⟪e,p⟫) := by
    apply lt_of_le_of_lt _ hl
    apply mul_le_mul_of_nonneg_left _ hδ.le
    unfold M
    linarith [hF _ hx']
  have hpos := (mul_pos hδ hbr).trans hlow
  have ha := pos_of_mul_pos_right hpos ht.le
  have hu : ⟪e,x⟫ ≤ 1 := (real_inner_le_norm e x).trans (by rw [hen,one_mul]; exact hx.le)
  have hb := hlow.trans_le (mul_le_of_le_one_left ha.le hu)
  rw [← mul_div_assoc] at hb
  have hsmall : δ * ‖S p‖ < (c-2*⟪e,p⟫)*r := by
    rw [S.norm_map]
    exact (mul_le_mul_of_nonneg_left hp' hδ.le).trans_lt ((div_lt_iff₀ hr).mp hb)
  rw [show (1+δ) • S p + c • e - p = (c-2*⟪e,p⟫) • e + δ • S p by rw [hS]; module]
  exact interior_cone_perturbation hs hball ha hδ hsmall

end P21481
