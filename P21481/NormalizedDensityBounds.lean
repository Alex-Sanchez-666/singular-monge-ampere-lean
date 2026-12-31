import P21481.AnnularInverseBound
import P21481.DensityPullbackBounds
open Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalized_density_bounds {d : ℕ} (hd : 1 < d) {ω : ℝ} (hω : 0 < ω) :
    let ρ := fun y : E => ((d:ℝ)*ω)⁻¹ * ‖y‖^(1-(d:ℝ))
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ M > (0:ℝ),
      ∀ (S : Set E) (L : E ≃ₗ[ℝ] E) (x : E),
      (∀ y ∈ S, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S →
      let D := (fun y => L (y-x)) '' S
      let f := fun z => ρ (x + L.symm z)
      (∀ z ∈ D, a ≤ f z ∧ f z ≤ b) ∧
      ∀ z ∈ D, ∀ w ∈ D, |f z - f w| ≤ M * ‖z-w‖ := by
  intro ρ
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  obtain ⟨a,ha,b,hb,M,hM,h⟩ := density_pullback_bounds (E := E)
    (K := ((d:ℝ)*ω)⁻¹) (p := 1-(d:ℝ)) (C := 4) (by positivity) (by linarith) (by norm_num)
  refine ⟨a,ha,b,hb,M,hM,?_⟩
  intro S L x hs hi D f
  have ht : ∀ z ∈ D, ‖x + L.symm z‖ ∈ Ioo (1/2:ℝ) 2 := by
    rintro _ ⟨y,hy,rfl⟩
    change ‖x + L.symm (L (y-x))‖ ∈ Ioo (1/2:ℝ) 2
    rw [L.symm_apply_apply,add_comm x,sub_add_cancel]
    exact hs y hy
  apply h D (fun z => x + L.symm z) (fun z hz => Ioo_subset_Icc_self (ht z hz))
  intro z _ w _
  rw [add_sub_add_left_eq_sub,← map_sub]
  exact annular_inverse_bound L x (fun u hu => (ht u (hi hu)).2) _

end P21481
