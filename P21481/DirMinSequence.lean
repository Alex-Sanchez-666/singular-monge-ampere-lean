import P21481.DirCoercivity
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
variable [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]

theorem dir_minimizing_sequence [Nontrivial E] (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty) (hc : Convex ℝ S) (L : ℝ≥0) :
    ∃ (F : ℕ → E → ℝ) (M B a : ℝ),
      (∀ n, DirAdmissible μ L (F n)) ∧ (∀ n, F n 0 ≤ M) ∧
      (∀ n, (∫ y, F n y ∂μ) ∈ Icc 0 B) ∧
      Tendsto (fun n => dirCost μ ν (closure S) (F n)) atTop (𝓝 a) ∧
      ∀ k, DirAdmissible μ L k → a ≤ dirCost μ ν (closure S) k := by
  let K := closure S
  let b := ν.real K
  have hb' : 0 ≤ b := measureReal_nonneg
  obtain ⟨R,_,hr⟩ := dir_large_ball μ hb'
  let C := μ.real (ball (0:E) R) * (L * R)
  have aux (k : E → ℝ) (hk : DirAdmissible μ L k) :
      k 0 - C ≤ dirCost μ ν K k ∧
      (∫ y, k y ∂μ) ≤ dirCost μ ν K k + b * k 0 := by
    have hu := dir_primal_continuous μ ho hb hc hne hk.1 hk.2.2 hk.2.1.uniformContinuous
    have hi := dir_cost_bound μ ν hb.isCompact_closure hk hu
    change (∫ y, k y ∂μ) - b * k 0 ≤ dirCost μ ν K k at hi
    have he := dir_anchor_bound μ (R:=R) hk
    unfold C
    constructor <;> linarith [mul_le_mul_of_nonneg_right hr (hk.1 0)]
  let T := dirCost μ ν K '' {k | DirAdmissible μ L k}
  have ht : T.Nonempty := by
    have hz : DirAdmissible μ L (fun _ => 0) :=
      ⟨fun _ => le_rfl,LipschitzWith.of_dist_le_mul (by intros; simp; positivity),integrable_zero _ _ _⟩
    exact ⟨_,_,hz,rfl⟩
  have hl : BddBelow T := by
    refine ⟨-C,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact le_trans (by linarith [(show DirAdmissible μ L k from hk).1 0]) (aux k hk).1
  obtain ⟨c,hc',ht',hm⟩ := exists_seq_tendsto_sInf ht hl
  choose F hF he using hm
  let M := c 0 + C
  have hM (n : ℕ) : F n 0 ≤ M := by
    unfold M
    linarith [(aux _ (hF n)).1,he n,hc' (Nat.zero_le n)]
  refine ⟨F,M,c 0 + b*M,sInf T,hF,hM,?_,?_,fun k hk => csInf_le hl ⟨k,hk,rfl⟩⟩
  · intro n
    refine ⟨integral_nonneg (show DirAdmissible μ L (F n) from hF n).1,?_⟩
    exact (aux _ (hF n)).2.trans (add_le_add ((he n).le.trans (hc' (Nat.zero_le n)))
      (mul_le_mul_of_nonneg_left (hM n) hb'))
  exact ht'.congr' (Eventually.of_forall fun n => (he n).symm)
end P21481
