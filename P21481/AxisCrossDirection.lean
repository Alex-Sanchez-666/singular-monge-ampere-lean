import P21481.RestrictedAxes
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

variable [FiniteDimensional ℝ E]

theorem axis_cross_direction (v w : OrthonormalBasis (Fin d) ℝ E) (j : Fin d) :
    ∃ x : E, x ≠ 0 ∧ (∀ i, j < i → ⟪v i,x⟫ = 0) ∧ x ∈ shortSpace w j.val := by
  let A : E →ₗ[ℝ] (Fin j.val → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (w ⟨i.val,by omega⟩)).toLinearMap
  let B : E →ₗ[ℝ] (Fin (d-j.val-1) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (v ⟨j.val+1+i.val,by omega⟩)).toLinearMap
  have hd : Module.finrank ℝ E = d := by simpa using Module.finrank_eq_card_basis v.toBasis
  have hk : LinearMap.ker (A.prod B) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hd]
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he := LinearMap.mem_ker.mp hx
  refine ⟨x,hne,?_,?_⟩
  · intro i hi
    let t : Fin (d-j.val-1) := ⟨i.val-j.val-1,by omega⟩
    have ht := congrFun (congrArg Prod.snd he) t
    change ⟪v ⟨j.val+1+t.val,by omega⟩,x⟫ = 0 at ht
    rwa [show (⟨j.val+1+t.val,by omega⟩ : Fin d) = i by ext; dsimp [t]; omega] at ht
  intro i hi
  exact congrFun (congrArg Prod.fst he) ⟨i.val,hi⟩

end P21481
