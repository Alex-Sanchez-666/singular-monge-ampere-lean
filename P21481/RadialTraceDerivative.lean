import P21481.EulerFirstIntegral
open Set Metric Filter Topology Asymptotics
namespace P21481

theorem radial_trace_derivative {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {F G : ℝ → C(S,ℝ)} (hc : ContinuousOn G (Ioi 0))
    (hd : ∀ r > 0, ∀ θ, HasDerivAt (fun t => F t θ) (G r θ) r)
    (r : ℝ) (hr : 0 < r) : HasDerivAt F (G r) r := by
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have hg : ContinuousAt G r := hc.continuousAt (isOpen_Ioi.mem_nhds hr)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioi.mem_nhds hr) (hg (ball_mem_nhds (G r) hε)))
  filter_upwards [ball_mem_nhds r hδ] with s hs
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε*‖s-r‖)).mpr
  intro θ
  let f := fun t : ℝ => F t θ - t * G r θ
  let g := fun t => G t θ - G r θ
  have hf (t) (ht : t ∈ ball r δ) : HasDerivWithinAt f (g t) (ball r δ) t := by
    have dh := (hd t (hb ht).1 θ).sub ((hasDerivAt_id' t).mul_const (G r θ))
    rw [one_mul] at dh
    exact dh.hasDerivWithinAt
  have hh (t) (ht : t ∈ ball r δ) : ‖g t‖ ≤ ε := by
    have hu : dist (G t) (G r) < ε := (hb ht).2
    rw [dist_eq_norm] at hu
    exact ((G t - G r).norm_coe_le_norm θ).trans hu.le
  have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le hf hh
    (mem_ball_self hδ) hs
  change ‖F s θ - F r θ - (s-r) * G r θ‖ ≤ ε * ‖s-r‖
  rw [show F s θ - F r θ - (s-r)*G r θ = f s - f r by unfold f; ring]
  exact h

end P21481
