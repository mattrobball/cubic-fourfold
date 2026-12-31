module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_extension
public import StacksFrontier.Cotangent.SheavesOfRings.InverseImageDerivationTransport
public import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleRingSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_extension

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry

universe u

/-- `schemeSiteExtensionFunctor` is the inverse image of modules along
`spaceEtaleToStackToposHom` followed by restriction of scalars along the inverse of
`spaceEtale_eTgt`. -/
theorem schemeSiteExtensionFunctor_eq {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    schemeSiteExtensionFunctor t B hV hW =
      Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
          (etaleTopology (schemeStack W).toSchPseudofunctor)
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)
          (spaceEtaleToStackToposHom t B hV hW)
          (B := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t))) ⋙
        Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1}
          (etaleTopology (schemeStack W).toSchPseudofunctor)
          (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom) := by rfl

end HodgeAtoms.Stack
