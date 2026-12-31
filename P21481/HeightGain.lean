import P21481.SectionHeight
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

noncomputable def heightGain (u : E → ℝ) (x : E) (v : ℝ) : ℝ :=
  sSup ((fun y : E => ⟪y,x⟫ - v) '' sectionAt univ u v)

theorem gain_attained [FiniteDimensional ℝ E] (hu : ∀ z, 0 ≤ u z)
    {R : ℝ} (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ∃ y ∈ sectionAt univ u t, heightGain u x t = ⟪y,x⟫ - t := by
  have hk : IsCompact (sectionAt univ u t) := by
    refine (isCompact_closedBall (0:E) (max 1 (t+1) * R)).of_isClosed_subset
      (sectionAt_isClosed _ _ _) ?_
    intro y hy
    exact section_height_bound (fun z _ => hu z) hb (by linarith : 0 < t+1)
      (show y ∈ sectionAt univ u (t+1) from fun z hz => (hy z hz).trans (by linarith))
  have hn : (sectionAt univ u t).Nonempty :=
    ⟨0,fun z _ => by rw [inner_zero_left]; linarith [hu z]⟩
  have hc : Continuous (fun y : E => ⟪y,x⟫ - t) := by fun_prop
  obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn hn hc.continuousOn
  exact ⟨y,hy,IsGreatest.csSup_eq ⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩⟩

end P21481
