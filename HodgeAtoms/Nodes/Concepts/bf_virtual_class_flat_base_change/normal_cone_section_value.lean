module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The value of a section of the conormal module at a point of the normal cone. -/
noncomputable def normalConeSectionValue {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (T : Over U) (ν : T ⟶ Over.mk i.normalConeToBase) (w : Γ(i.conormal.obj, ⊤)) : Γ(T.left, ⊤) :=
  conePointSectionValue i.conormal T (ν ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) w

end HodgeAtoms.Stack
