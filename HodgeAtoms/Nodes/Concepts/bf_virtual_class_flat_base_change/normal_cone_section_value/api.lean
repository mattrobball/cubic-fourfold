module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The value at a point of the normal cone is the value at its image in the conormal spectrum. -/
theorem normalConeSectionValue_def {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (T : Over U) (ν : T ⟶ Over.mk i.normalConeToBase) (w : Γ(i.conormal.obj, ⊤)) :
    normalConeSectionValue i T ν w =
      conePointSectionValue i.conormal T (ν ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) w := by
  rfl

/-- The value at a restricted point is the pullback of the value. -/
theorem normalConeSectionValue_comp {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {T' T : Over U} (f : T' ⟶ T) (ν : T ⟶ Over.mk i.normalConeToBase) (w : Γ(i.conormal.obj, ⊤)) :
    normalConeSectionValue i T' (f ≫ ν) w = f.left.appTop (normalConeSectionValue i T ν w) := by
  exact (congrArg (fun a => conePointSectionValue i.conormal T' a w) (Category.assoc _ _ _)).trans
    (conePointSectionValue_comp i.conormal f _ w)

end HodgeAtoms.Stack
