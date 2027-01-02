import P21481.DirMaximizer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Perturbing the obstacle on a compact interior set cannot affect
the conjugate at large slopes. No convexity of the perturbation is needed. -/
theorem dir_unchanged_outside (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hf : ContinuousOn f K)
    {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    (hz : ∀ x ∈ K, x ∉ A → f x = 0) :
    ∃ R : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ y ∉ closedBall (0:E) R,
      openConjugate K (fun x => u x - t * f x) y = openConjugate K u y := by
  obtain ⟨B,hB,hb⟩ := (hk.image_of_continuousOn hu).isBounded.exists_pos_norm_le
  obtain ⟨C,hC,hc⟩ := (hk.image_of_continuousOn hf).isBounded.exists_pos_norm_le
  obtain ⟨R,hr⟩ := dir_local_bound ha hs (add_pos hB hC).le
  have hu' (x : E) (hx : x ∈ K) : |u x| ≤ B := hb _ (mem_image_of_mem _ hx)
  refine ⟨R,?_⟩
  intro t ht y hy
  let v := fun x => u x - t * f x
  have hv : ContinuousOn v K := hu.sub (continuousOn_const.mul hf)
  have hv' (x : E) (hx : x ∈ K) : |v x| ≤ B+C := by
    apply (abs_sub _ _).trans
    apply add_le_add (hu' x hx)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hc _ (mem_image_of_mem _ hx))
  obtain ⟨x,hx,hp,he⟩ := dir_maximizer hk hne hu y
  obtain ⟨z,hz',hq,he'⟩ := dir_maximizer hk hne hv y
  have fx := hz x hx (fun h => hy (mem_closedBall_zero_iff.mpr
    (hr u (fun a ha => (hu' a ha).trans (le_add_of_nonneg_right hC.le)) x h y hp)))
  have fz := hz z hz' (fun h => hy (mem_closedBall_zero_iff.mpr (hr v hv' z h y hq)))
  change openConjugate K v y = _
  apply le_antisymm
  · rw [he']
    rw [show v z = u z by simp [v,fz]]
    exact open_conjugate_lower (dir_finite hk hu) y hz'
  · rw [he]
    have h := open_conjugate_lower (dir_finite hk hv) y hx
    rwa [show v x = u x by simp [v,fx]] at h
end P21481
