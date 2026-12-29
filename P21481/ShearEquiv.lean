import P21481.ShearDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {d k : ℕ}

theorem shear_equivalence (hd : Module.finrank ℝ E = d)
    (v : OrthonormalBasis (Fin d) ℝ E) (hk : k < d)
    (A : E →ₗ[ℝ] E) (hl : ∀ j : Fin d, j.val < k → A (v j) = 0)
    (hs : ∀ i : Fin d, k ≤ i.val → ∀ x, ⟪v i,A x⟫ = -⟪v i,x⟫)
    {η l : ℝ} (he : 0 < η) (hp : 0 < l) :
    ∃ S : E ≃ₗ[ℝ] E, volumeFactor S = η^d*l^(d-k) ∧
      ∀ x, S x = η • (x + (1-l) • A x) := by
  let B := η • (LinearMap.id + (1-l) • A)
  have hb : LinearMap.det B = η^d*l^(d-k) := by
    rw [show B = η • (LinearMap.id + (1-l) • A) from rfl,
      LinearMap.det_smul,hd,shear_det v hk A hl hs]
  have hpos : 0 < LinearMap.det B := by rw [hb]; positivity
  exact ⟨B.equivOfDetNeZero hpos.ne',(abs_of_pos hpos).trans hb,fun _ => rfl⟩
end P21481
