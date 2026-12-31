module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import all HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The section equation that defines `DmRelativeDifferentialOnSections`. -/
theorem dmRelativeDifferentialOnSections_iff {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1) :
    DmRelativeDifferentialOnSections hX hY hX' hY' p p' g d ↔
      ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
        (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.obj (op U))
        (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf _ ⋙
            sheafCompose (etaleTopology Y'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
              (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
          (inducedEtaleRingedToposMorphism g hY hY').geometric a
          (((dmModulePullbackAdj g hY hY').homEquiv _ _ d).val.app (op V)
            ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) =
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) := by
  rfl

end HodgeAtoms
