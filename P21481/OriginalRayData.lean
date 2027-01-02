import P21481.RayRealization
import P21481.ContactRigidity
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem original_ray_data [Nontrivial E] {e : E} {a : ℕ}
    (ha : 0 < a) (hd : Module.finrank ℝ E = a+3) (he : ‖e‖ = 1)
    (rock : ContactSum (rayDomain e a) (supportConjugate (rayDomain e a) (rayH e a))) :
    let X := rayDomain e a
    let u := supportConjugate X (rayH e a)
    let g := extQuantile X u
    extDomain X u = univ ∧ ConvexOn ℝ univ g ∧ (∀ x : E, 0 ≤ g x) ∧
    {x | g x = 0} = missingRay e ∧
    μ (slopeImage univ g (ball (0:E) 1)ᶜ) = 0 ∧
    ∀ K : Set E, IsCompact K → K ⊆ ball (0:E) 1 →
      ∃ c > (0:ℝ), ∀ A : Set E, IsOpen A → A ⊆ K →
        ENNReal.ofReal c * μ A ≤ μ (slopeImage univ g A) := by
  intro X u g
  obtain ⟨ht,ho,hX,hB,_,_,⟨c,C,hc,hC,hp⟩,_,_,_⟩ := ray_realization μ ha hd he
  obtain ⟨_,hf,hu,h0,hl,hm,_,_,_,_⟩ := ht
  rw [← hl] at hf
  have hb : ∀ M : ℝ, 0 < M → ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M →
        l ≤ X.indicator (inverseDensity μ (rayF e a) (rayJ e a)) y ∧
        X.indicator (inverseDensity μ (rayF e a) (rayJ e a)) y ≤ L := by
    intro M _
    refine ⟨c,C,hc,hC,Eventually.of_forall fun y hy => ?_⟩
    rw [indicator_of_mem hy.1]
    exact hp y hy.1
  have hs := fun z (hz : z ∈ ball (0:E) 1) => slopes_in_closure hu
    (dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hu) hf) hX hz
  have hz : (0:E) ∈ ball (0:E) 1 := mem_ball_self one_pos
  have hm0 : (0:E) ∈ slopes (ball 0 1) u 0 := by rw [hm]; exact rfl
  have hy : (0:E) ∈ closure X := hs 0 hz hm0
  have hne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hy
    exact hy
  have hD : extDomain X u = univ := by
    obtain ⟨M,_,hM⟩ := hB.closure.exists_pos_norm_le
    apply eq_univ_of_forall
    intro x
    have h := ext_shift hne (ball_in_ext X hu hz) (v:=x) (b:=M*‖x‖)
      (fun z hz' => (real_inner_le_norm z x).trans
        (mul_le_mul_of_nonneg_right (hM z hz') (norm_nonneg _)))
    simpa only [zero_add] using h.1
  have hd0 : dualBall u 0 = 0 := by
    rw [dualBall_eq_of_slope hu hz hm0,h0,inner_zero_left,sub_zero]
  have hzero : (0:E) ∈ slopes (closure X) (dualBall u) 0 :=
    fun z _ => (dual_pair_iff hu hz).mpr hm0 z trivial
  have he0 : -e ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))
  have hn : -e ∈ outerNormals X 0 := by
    rw [rayDomain_normals ha he]
    exact ⟨-1,by norm_num,by simp⟩
  have hp' := boundary_contact_ray hzero hn
  rw [zero_add] at hp'
  have hset := (contact_rigidity hu hl ho hX hf hb rock hm hy ⟨0,hz,hzero⟩
    ⟨-e,hp',0,hzero,he0⟩).2
  rw [ext_contact hy,rayDomain_normals ha he] at hset
  refine ⟨hD,by rw [← hD]; exact ext_convex u hne,?_,?_,?_,?_⟩
  · intro x
    have h := ext_lower (show x ∈ extDomain X u by rw [hD]; trivial) hy
    simpa only [hd0,inner_zero_left,sub_zero] using h
  · change {z ∈ extDomain X u | extQuantile X u z = ⟪(0:E),z⟫ - dualBall u 0} = missingRay e at hset
    simpa only [hD,mem_univ,true_and,hd0,inner_zero_left,sub_zero] using hset
  · rw [← hD]
    apply measure_mono_null _ (hX.addHaar_frontier μ)
    rintro y ⟨x,hx,hp''⟩
    have hxD : x ∈ extDomain X u := by rw [hD]; trivial
    have hy' := ext_slopes_in_closure hne hX hxD hp''
    refine ⟨hy',fun hi => hx ?_⟩
    have h := (ext_duality hu hs hxD hy').mp hp''
    rw [slopes_restrict (dual_convex hu) (subset_univ _)
      (interior_mono subset_closure hi)] at h
    exact interior_ranks hu hl ho hX hb (interior_subset hi) h
  · rw [← hD]
    exact ext_lower_mass hu hl hX hf hb
end P21481
