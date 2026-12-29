import P21481.Inward
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

omit [FiniteDimensional ℝ E] in
theorem exposed_sum_rigidity {K C : Set E} (ho : IsOpen X) (hne : X.Nonempty)
    (hk : IsCompact K) (hk0 : K.Nonempty) (hb : ∀ z ∈ K, ‖z‖ ≤ 1)
    (hs : ∀ z ∈ C, ∃ w ∈ K, ∃ n ∈ outerNormals X y, z = w+n)
    (H : ∀ e ∈ K, e ≠ 0 → ∀ p, ¬ ExposesAt C e p) :
    (0:E) ∈ K ∧ C ⊆ outerNormals X y := by
  have h (z : E) (hz : z ∈ X) :
      (0:E) ∈ K ∧ ∀ w ∈ K, ⟪w,z-y⟫ ≤ 0 := by
    obtain ⟨r,hr,hrz⟩ := Metric.isOpen_iff.mp ho z hz
    let a := r/4
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨e,he,hm⟩ := hk.exists_isMaxOn hk0
      (show Continuous (fun w : E => ⟪z-y,w⟫ + a*‖w‖^2) by fun_prop).continuousOn
    have hmax : ∀ w ∈ K, ⟪z-y,w⟫ + a*‖w‖^2 ≤ ⟪z-y,e⟫ + a*‖e‖^2 := fun _ hw => hm hw
    have hmem : y + (z-y + (2*a) • e) ∈ X := by
      apply hrz
      rw [← add_assoc,add_sub_cancel,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2*a)]
      nlinarith [hb e he,show a = r/4 from rfl]
    have he0 : e = 0 := by
      by_contra hn
      exact H e he hn _ (expose_sum ho (quadratic_exposes ha hmax) hmem hs)
    subst e
    refine ⟨he,?_⟩
    intro w hw
    have hh := hmax w hw
    simp only [inner_zero_right,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      mul_zero,add_zero] at hh
    rw [real_inner_comm]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hh
  obtain ⟨z,hz⟩ := hne
  refine ⟨(h z hz).1,?_⟩
  intro w hw t ht
  obtain ⟨v,hv,n,hn,rfl⟩ := hs w hw
  rw [inner_add_left]
  exact add_nonpos ((h t ht).2 v hv) (hn t ht)
end P21481
