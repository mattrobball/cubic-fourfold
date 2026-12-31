module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCartesianModuleFaces

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_mate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_dm_mate

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The section criterion for the differential in arbitrary identifications
of the modules at both ends of the square. -/
theorem dmRelativeDifferential_of_transportedMate {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    {Mn : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor))}
    {Mk : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y'.toSchPseudofunctor))}
    (u₀ : (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶ Mn)
    (v₀ : Mk ⟶ (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (t : (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hY hY')).obj Mn ⟶ Mk) :
    let r := inducedEtaleRingedToposMorphism g hY hY'
    let G := Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor) r
    (
      ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
        (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.obj (op U))
        (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
        v₀.val.app (op U) (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf _ ⋙
            sheafCompose (etaleTopology Y'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj Mk)
          (inducedEtaleRingedToposMorphism g hY hY').geometric a
          ((Sheaf.modulePullbackMateOnTypes (inducedEtaleRingedToposMorphism g hY hY') Mn Mk t).hom.app
            (op V) (u₀.val.app (op V)
            ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)))) =
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b)) →
      ∃ z : dmModulePullback g hY hY' ≅ G,
        DmRelativeDifferentialOnSections hX hY hX' hY' p p' g (z.hom.app _ ≫ G.map u₀ ≫ t ≫ v₀) := by
  intro r G h
  apply dmRelativeDifferential_of_moduleMate
  intro V U a b
  exact (modulePullbackMate_transport_evaluation (inducedEtaleRingedToposMorphism g hY hY')
    u₀ v₀ t V U a
    ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)).trans
      (h V U a b)

end HodgeAtoms.Stack
