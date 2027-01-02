import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

/-- The convex potential for a finite family of target sites with variable heights. -/
noncomputable def siteEnvelope (x : E) : ℝ := ⨆ i, ⟪p i,x⟫ + w i

omit [Nonempty ι] in
theorem site_le_envelope (x : E) (i : ι) :
    ⟪p i,x⟫ + w i ≤ siteEnvelope p w x :=
  le_ciSup (finite_range (fun j => ⟪p j,x⟫ + w j)).bddAbove i

theorem site_active (x : E) : ∃ i, siteEnvelope p w x = ⟪p i,x⟫ + w i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪p j,x⟫ + w j)
    Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ j)) (site_le_envelope p w x i)⟩

theorem site_convex {D : Set E} (hD : Convex ℝ D) : ConvexOn ℝ D (siteEnvelope p w) := by
  refine ⟨hD, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨i,hi⟩ := site_active p w (a • x + b • y)
  rw [hi,inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (site_le_envelope p w x i) ha,
    mul_le_mul_of_nonneg_left (site_le_envelope p w y i) hb,
    congrArg (fun t : ℝ => t * w i) hab]

omit [Nonempty ι] in
theorem site_gradient [FiniteDimensional ℝ E] {x : E} (hx : x ∈ ball (0:E) 1)
    (hd : DifferentiableAt ℝ (siteEnvelope p w) x)
    {i : ι} (hi : siteEnvelope p w x = ⟪p i,x⟫ + w i) :
    gradient (siteEnvelope p w) x = p i := by
  apply gradient_eq_slope isOpen_ball hx hd
  intro z _
  rw [hi,inner_sub_right]
  linarith [site_le_envelope p w z i]

end P21481
