module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCartesianModuleFaces

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- A section calculation with the ringed topos adjunction gives the
differential map for the chosen DM pullback by uniqueness of left adjoints. -/
theorem dmRelativeDifferential_of_moduleMate {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor) (structureSheafCommRing Y'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hY hY')).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1) :
    let r := inducedEtaleRingedToposMorphism g hY hY'
    let G := Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor) r
    let adj := Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor) r
    (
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
          ((adj.homEquiv _ _ d).val.app (op V)
            ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) =
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b)) →
      ∃ z : dmModulePullback g hY hY' ≅ G,
        DmRelativeDifferentialOnSections hX hY hX' hY' p p' g (z.hom.app _ ≫ d) := by
  intro r G adj h
  refine ⟨Adjunction.leftAdjointUniq (dmModulePullbackAdj g hY hY') adj, ?_⟩
  apply (dmRelativeDifferentialOnSections_iff ..).mpr
  intro V U a b
  rw [Stacks.CategoryTheory.leftAdjointUniq_homEquiv_comp]
  exact h V U a b

end HodgeAtoms.Stack
