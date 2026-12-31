module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.SheafLevelMayerVietoris
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectivesEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfModuleOverObjectEssentiallySmall
import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing_mv

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- **The slice direct image `j_{V,*} j_V^{-1}` preserves injective objects** on the small
étale site of a Deligne--Mumford stack: restriction to the slice preserves injectives
(essentially small site) and is exact, and direct image back along the localization preserves
injectives since its left adjoint (extension by zero) preserves monomorphisms. -/
theorem preservesInjectiveObjects_directImage {X : StackInGroupoids.{u}}
    [CategoryTheory.Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)]
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (Stacks.CechSite.SheafLevel.directImage
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V).PreservesInjectiveObjects := by
  haveI h1 : (SheafOfModules.overFunctor.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V).PreservesInjectiveObjects :=
    Stacks.Cohomology.Localization.preservesInjectiveObjects_overFunctor_of_essentiallySmall _ _ V
  haveI hpair := (CategoryTheory.exactFunctor_iff _).1
    (Stacks.Cohomology.Localization.OfEssentiallySmall.restriction_exact _
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V)
  haveI h3 : (SheafOfModules.overFunctor.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V).PreservesMonomorphisms :=
    Stacks.preservesMonomorphisms_of_isExact
      (SheafOfModules.pushforward.{u + 1} (SheafOfModules.pushforwardOver
        (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V))
      (SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V)
      ⟨hpair.1, hpair.2⟩
  haveI h4 : (SheafOfModules.pushforward.{u + 1} (SheafOfModules.pushforwardOver
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (F := SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V)
      (SheafOfModules.overPushforwardOverAdj V)
  exact inferInstanceAs (SheafOfModules.overFunctor.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V ⋙
    SheafOfModules.pushforward.{u + 1} (SheafOfModules.pushforwardOver
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V)).PreservesInjectiveObjects

end HodgeAtoms.Stack
