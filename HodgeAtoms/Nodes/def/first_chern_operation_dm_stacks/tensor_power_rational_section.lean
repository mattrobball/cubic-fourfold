module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pure tensor power of a rational section: the germ of the pure tensor power
representative, a rational section of the `k`-fold sheaf tensor power of the transport of
`F` to the commutative structure sheaf, transported back to the structure sheaf. -/
@[blueprint "tensor_power_rational_section"]
noncomputable def tensorPowerRationalSection
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ) :
    rationalSection X F →
      rationalSection X
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison X).hom).obj F) k).1) :=
  rationalSection.lift
    (fun r => rationalSection.mk (tensorPowerRepresentative F k r))
    (fun _ _ h => rationalSection.sound
      (tensorPowerRepresentative_germRelation F k h))

end HodgeAtoms.Stack
