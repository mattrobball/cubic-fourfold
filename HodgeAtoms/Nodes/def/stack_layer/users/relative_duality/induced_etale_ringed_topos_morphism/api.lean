module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The geometric component of `inducedEtaleRingedToposMorphism` is `inducedEtaleGeometricMorphism`. -/
theorem inducedEtaleRingedToposMorphism_geometric {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    (inducedEtaleRingedToposMorphism g hX hX').geometric =
      inducedEtaleGeometricMorphism g hX hX' := by
  rfl

/-- The structure map of `inducedEtaleRingedToposMorphism` is the inverse-image adjunct of
`structureSheafRingMap`. -/
theorem inducedEtaleRingedToposMorphism_structureMap {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    (inducedEtaleRingedToposMorphism g hX hX').structureMap =
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (inducedEtaleGeometricMorphism g hX hX')).homEquiv
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)).symm
        (structureSheafRingMap g hX hX') := by
  rfl

end HodgeAtoms.Stack
