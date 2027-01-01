import P21481.OrderedBlocks
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem ordered_projection_plane (V W : Submodule ℝ E)
    (hw : W ≠ ⊤) (hn : W ≠ ⊥) {p : ℝ} (hp : 0 < p)
    (h : OrderedBlocks V (fun y => ‖W.starProjection y‖^p)) : W = V := by
  let H := fun y => ‖W.starProjection y‖^p
  have transfer {x y : E} (hx : x ∈ W) (he : ‖x‖ = ‖y‖) (hh : H x ≤ H y) : y ∈ W := by
    have hl := (Real.rpow_le_rpow_iff (norm_nonneg (W.starProjection x))
      (norm_nonneg (W.starProjection y)) hp).mp hh
    rw [W.starProjection_eq_self_iff.mpr hx,he] at hl
    exact (W.mem_iff_norm_starProjection y).mpr (le_antisymm (W.norm_starProjection_apply_le y) hl)
  have orbit {S : Submodule ℝ E} {x : E} (hx : x ∈ W) (hne : x ≠ 0)
      (ho : ∀ y ∈ S, ‖x‖ = ‖y‖ → H x ≤ H y) : S ≤ W := by
    intro y hy
    by_cases hz : y = 0
    · rw [hz]; exact W.zero_mem
    let t := ‖x‖/‖y‖
    have ht : 0 < t := div_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hz)
    have he : ‖x‖ = ‖t • y‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ (norm_pos_iff.mpr hz).ne']
    have hm := transfer hx he (ho _ (S.smul_mem t hy) he)
    simpa only [inv_smul_smul₀ ht.ne'] using W.smul_mem t⁻¹ hm
  have hshort (z : E) (hz : z ∈ Vᗮ) (hm : z ∈ W) : z = 0 := by
    by_contra hne
    have hv : V ≤ W := orbit hm hne (fun y hy he => h.order _ hy _ hz he.symm)
    have hf : Vᗮ ≤ W := by
      apply orbit hm hne
      intro y hy he
      have ha := h.radial 0 V.zero_mem z hz 0 V.zero_mem y hy rfl he
      rw [zero_add,zero_add] at ha
      exact ha.le
    apply hw
    apply top_unique
    intro x _
    have ha := W.add_mem (hv (V.starProjection_apply_mem x)) (hf (Vᗮ.starProjection_apply_mem x))
    rwa [Submodule.starProjection_add_starProjection_orthogonal] at ha
  have hle : W ≤ V := by
    intro y hy
    let x := V.starProjection y
    let z := Vᗮ.starProjection y
    have hx : x ∈ V := V.starProjection_apply_mem y
    have hz : z ∈ Vᗮ := Vᗮ.starProjection_apply_mem y
    have he : x+z = y := Submodule.starProjection_add_starProjection_orthogonal (K:=V) y
    have h1 : x+z ∈ W := by rw [he]; exact hy
    have ha := h.radial _ hx _ hz _ hx _ (Vᗮ.neg_mem hz) rfl (norm_neg z).symm
    have he' : ‖x+z‖ = ‖x + -z‖ := by
      have h0 := (V.mem_orthogonal z).mp hz x hx
      have h0' := (V.mem_orthogonal (-z)).mp (Vᗮ.neg_mem hz) x hx
      have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x z h0
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),pow_two,pow_two,hh,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0',norm_neg]
    have h2 := transfer h1 he' ha.le
    have hm : z ∈ W := by
      convert W.smul_mem (1/2:ℝ) (W.sub_mem h1 h2) using 1
      module
    rw [hshort z hz hm,add_zero] at he
    rwa [← he]
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  apply le_antisymm hle
  apply orbit hx hne
  intro y hy he
  have ha := h.radial _ (hle hx) 0 Vᗮ.zero_mem _ hy 0 Vᗮ.zero_mem he rfl
  rw [add_zero,add_zero] at ha
  exact ha.le

end P21481
