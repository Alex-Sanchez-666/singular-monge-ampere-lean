import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

open Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_join {S T : Set E} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let f := fun p : (E × E) × ℝ => p.2 • p.1.1 + (1-p.2) • p.1.2
  have he : convexJoin ℝ S T = f '' ((S ×ˢ T) ×ˢ Icc 0 1) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,a,b,ha,hb,hab,rfl⟩
      refine ⟨((x,y),a),⟨⟨hx,hy⟩,ha,by change a ≤ 1; linarith⟩,?_⟩
      simp only [f,show 1-a=b by linarith]
    · rintro ⟨⟨⟨x,y⟩,a⟩,⟨⟨hx,hy⟩,ha,ha'⟩,rfl⟩
      exact ⟨x,hx,y,hy,a,1-a,ha,sub_nonneg.mpr ha',by linarith,rfl⟩
  rw [he]
  exact ((hs.prod ht).prod isCompact_Icc).image (by unfold f; fun_prop)
end P21481
