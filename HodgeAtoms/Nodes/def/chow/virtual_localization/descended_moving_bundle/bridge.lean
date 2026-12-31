module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

seal DerivedCategory.Q
/-- In a stack, two module maps with the same degree-zero image in the derived category are
equal: the degree-zero embedding `DerivedCategory.singleFunctor` is fully faithful. -/
theorem single_map_injective {X : StackInGroupoids.{u}} {M N : DifferentialStackModules X}
    {f g : M ⟶ N}
    (h : DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (DifferentialStackModules X) 0).map f) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (DifferentialStackModules X) 0).map g)) :
    f = g :=
  (Functor.FullyFaithful.ofFullyFaithful
    (DerivedCategory.singleFunctor (DifferentialStackModules X) 0)).map_injective h

/-- A module map whose degree-zero image is the defining composite is the chosen descended
moving differential. -/
theorem eq_descendedMovingDifferential_of_comp_eq {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    {f : R.moving.bundles.complex.X 0 ⟶
      (dmModulePullback (trivialActionUnderlyingMap D.inclusion.stack D.ambient
        D.inclusion.equivariant).left D.ambient.isDM.1 D.inclusion.isDM.1).obj
        (dmBaseDifferentials D.ambient.isDM.1 D.ambient.toStackOver.toBase)}
    (h : DerivedCategory.Q.map
      ((CochainComplex.singleFunctor
        (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map f) =
      R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentialsByUnderlying) :
    f = descendedMovingDifferential R :=
  single_map_injective (h.trans (descendedMovingDifferential_spec R).symm)

end HodgeAtoms
