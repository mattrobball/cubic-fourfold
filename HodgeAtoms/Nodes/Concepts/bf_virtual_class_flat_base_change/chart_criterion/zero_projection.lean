module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap

public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace HodgeAtoms.Stack

/-- Project a differential to its source in degree minus one, with a compatible
projection after applying a functor preserving zero morphisms. -/
theorem chartZeroProjection {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {M G : C} (d : M ⟶ G) :
    ∃ (Z : C) (d' : M ⟶ Z) (s : Arrow.mk d ⟶ Arrow.mk d')
      (sEt : Arrow.mk (F.map d) ⟶ Arrow.mk (F.map d')),
      IsZero (F.obj Z) ∧ s.left = 𝟙 M ∧ sEt.left = 𝟙 (F.obj M) ∧
        sEt.left = F.map s.left ∧ sEt.right = F.map s.right := by
  let s : Arrow.mk d ⟶ Arrow.mk (0 : M ⟶ (0 : C)) :=
    Arrow.homMk (𝟙 M) 0 (by simp)
  exact ⟨_, _, s, F.mapArrow.map s, F.map_isZero (isZero_zero C), rfl, F.map_id M, rfl, rfl⟩

end HodgeAtoms.Stack
