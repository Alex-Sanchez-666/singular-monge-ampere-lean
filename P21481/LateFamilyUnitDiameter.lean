import P21481.LateFamilyCompact
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

variable {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem lateFamily_unit_diameter {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hc : C ∈ lateFamily U s) :
    diam (C ⟨1,show (0:ℝ) < 1 from one_pos⟩ : Set E) = 1 := by
  let u : Ioi (0:ℝ) := ⟨1,show (0:ℝ) < 1 from one_pos⟩
  obtain ⟨i,f,t,A,_,_,_,hp,ha⟩ := lateFamily_sequence hc
  have hu : Tendsto (fun n => A n u) atTop (𝓝 (C u)) :=
    ((continuous_eval_const u).tendsto C).comp ha
  have hh (n : ℕ) : diam (A n u : Set E) = 1 := by
    have hd := (hp n).2.2.1 _ (hp n).1
    rw [(hp n).2.2.2 u,diam_smul₀,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    change _ * diam (sectionAt univ (f n) (t n * 1)) = _
    rw [mul_one,inv_mul_cancel₀ hd.ne']
  exact tendsto_nhds_unique ((compact_diam_continuous.tendsto _).comp hu)
    (tendsto_const_nhds.congr (fun n => (hh n).symm))

end P21481
