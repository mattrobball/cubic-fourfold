module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion

/-!
# Full arrows of a truncated obstruction theory

An arrow from the obstruction complex to the full cotangent object whose truncation is the arrow of
the truncated theory.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.TorusObstructionFixedData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (D : TorusObstructionFixedData k)

/-- The arrow `φ` to the full cotangent object lifts the arrow of the truncated theory. -/
def IsFullArrow (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) : Prop :=
  D.theory.phi = φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
    (D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)

/-- An arrow is full when its truncation is the arrow of the truncated theory. -/
theorem isFullArrow_iff (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) :
    D.IsFullArrow φ ↔ D.theory.phi = φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (D.theory.presentation.cotangentObject D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) :=
  (Iff.rfl)

end HodgeAtoms.TorusObstructionFixedData
