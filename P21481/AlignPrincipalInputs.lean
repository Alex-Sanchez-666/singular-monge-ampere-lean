import P21481.IsometrySubsequence
import P21481.AlignedOperator
import P21481.PrincipalDomination
import P21481.PrincipalFrame
open Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem align_principal_inputs (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q)) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → E ≃ₗᵢ[ℝ] E), StrictMono φ ∧
      let A := fun n => (S n).toLinearEquiv.trans (D (φ n))
      Tendsto (fun n => (A n).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q) ∧
      ∀ᶠ n in atTop, ∀ x, ‖Q x‖ ≤ 2 * ‖A n x‖ := by
  let p := fun n => Classical.choice (principal_frame_exists (D n) rfl)
  let v := (p 0).v
  let R := fun n => v.equiv (p n).v (Equiv.refl _)
  obtain ⟨φ,U,hφ,hR⟩ := isometry_subsequence R
  let S := fun n => U.symm.trans (R (φ n))
  let A := fun n => (S n).toLinearEquiv.trans (D (φ n))
  have ht : Tendsto (fun n => (A n).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 Q) := aligned_operator_limit _ Q (R ∘ φ) U (hD.comp hφ.tendsto_atTop) hR
  refine ⟨φ,S,hφ,ht,principal_domination (v.map U) (fun n => (p (φ n)).w)
    (fun n => (p (φ n)).l) _ Q ht ?_⟩
  intro n i
  change D (φ n) (R (φ n) (U.symm (U (v i)))) = _
  rw [U.symm_apply_apply]
  have he : R (φ n) (v i) = (p (φ n)).v i := by simp [R]
  rw [he]
  exact (p (φ n)).forward i
end P21481
