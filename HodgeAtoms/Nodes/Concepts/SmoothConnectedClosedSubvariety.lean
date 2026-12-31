module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- A smooth connected closed subvariety of a complex variety, represented by
native schemes and structure morphisms. Each scheme is integral, separated,
and of finite type over `Spec ℂ`. -/
@[blueprint "change.52b9549a193c72ca561bb34b"]
def HodgeAtoms.SmoothConnectedClosedSubvariety
    {X Z : Scheme}
    (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (i : Z ⟶ X)
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  IsIntegral X ∧ IsSeparated fX ∧ FiniteType fX ∧
  IsIntegral Z ∧ IsSeparated fZ ∧ FiniteType fZ ∧
  IsClosedImmersion i ∧ i ≫ fX = fZ ∧ ConnectedSpace Z ∧ Smooth fZ

end
