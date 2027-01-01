import P21481.LateFamilyUnitDiameter
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

noncomputable def longDimension (C : C(Ioi (0:ℝ), NonemptyCompacts E)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (sectionDomain C))

omit [FiniteDimensional ℝ E] in
theorem sectionDomain_span {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (W : Submodule ℝ E) (hw : IsClosed (W : Set E))
    {O : Set W} (ho : IsOpen O) (hn : O.Nonempty)
    (he : sectionDomain C = closure (W.subtype '' O)) :
    Submodule.span ℝ (sectionDomain C) = W := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rw [he]
    apply closure_minimal _ hw
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  let V := Submodule.span ℝ (sectionDomain C)
  have hm (z : W) (hz : z ∈ O) : (z:E) ∈ V :=
    Submodule.subset_span (by rw [he]; exact subset_closure ⟨z,hz,rfl⟩)
  obtain ⟨a,ha⟩ := hn
  intro y hy
  let z : W := ⟨y,hy⟩
  have ht : Tendsto (fun t : ℝ => a + t • z) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a + t • z) := by fun_prop
    simpa using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  obtain ⟨t,ht0,ht'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (ho.mem_nhds ha))).exists
  have hs : t • y ∈ V := by
    have hh := V.sub_mem (hm _ ht') (hm a ha)
    change (a:E) + t • y - (a:E) ∈ V at hh
    rwa [add_sub_cancel_left] at hh
  simpa only [inv_smul_smul₀ (ne_of_gt (show 0 < t from ht0))] using V.smul_mem t⁻¹ hs

theorem lateFamily_min_dimension {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    (hn : (lateFamily U s).Nonempty) :
    ∃ A ∈ lateFamily U s, 0 < longDimension A ∧
      ∀ B ∈ lateFamily U s, longDimension A ≤ longDimension B := by
  classical
  have he : ∃ k, ∃ A ∈ lateFamily U s, longDimension A = k := by
    obtain ⟨A,hA⟩ := hn
    exact ⟨_,A,hA,rfl⟩
  obtain ⟨A,hA,hk⟩ := Nat.find_spec he
  refine ⟨A,hA,?_,fun B hB => hk.le.trans (Nat.find_min' he ⟨B,hB,rfl⟩)⟩
  by_contra! hz
  have hb := Submodule.finrank_eq_zero.mp
    (show Module.finrank ℝ (Submodule.span ℝ (sectionDomain A)) = 0 from Nat.eq_zero_of_le_zero hz)
  let u : Ioi (0:ℝ) := ⟨1,show (0:ℝ) < 1 from one_pos⟩
  have hm (x : E) (hx : x ∈ (A u : Set E)) : x = 0 := by
    have h : x ∈ Submodule.span ℝ (sectionDomain A) :=
      Submodule.subset_span (subset_closure (mem_iUnion.mpr ⟨u,hx⟩))
    rwa [hb,Submodule.mem_bot] at h
  have hd : diam (A u : Set E) ≤ 0 := by
    apply diam_le_of_forall_dist_le le_rfl
    intro x hx y hy
    rw [hm x hx,hm y hy,dist_self]
  exact one_pos.not_ge ((lateFamily_unit_diameter hA).symm.le.trans hd)

end P21481
