module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_scheme_stack_acyclic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.FirstCohomologyAndExtensions
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyAbelianComparison
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- On an affine scheme the morphisms in the derived category of étale modules from the
structure sheaf in degree zero to a quasi-coherent module in degree `-1` vanish. -/
theorem affineObstruction_unit_vanishing
    (T : Scheme.{u}) [IsAffine T]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))]
    (M : DifferentialStackModules (schemeStack T))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) M) :
    Subsingleton ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) := by
  let J := etaleTopology (schemeStack T).toSchPseudofunctor
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  have hH := subsingleton_sheafH_schemeStack_of_isAffine T M hM 1 (by decide)
  let eComp :=
    (Stacks.Cohomology.ModuleAbelianComparison.moduleFunctorHIsoOfIsTerminal.{u + 1, u + 1, u + 1}
      J R (schemeStackIdIsTerminal T) 1).app M
  have hBig : Subsingleton
      ((Stacks.Cohomology.BiggerSiteModules.moduleFunctorH.{u + 1, u + 1, u + 1} J R 1).obj M) :=
    Subsingleton.intro fun x y =>
      eComp.addCommGroupIsoToAddEquiv.toEquiv.injective (hH.allEq _ _)
  let eChg :
      @Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
          (SheafOfModules.unit R) M 1 ≃
        ((Stacks.Cohomology.BiggerSiteModules.moduleFunctorH.{u + 1, u + 1, u + 1}
          J R 1).obj M) :=
    @Ext.chgUniv _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R)) _
      (SheafOfModules.unit R) M 1
  have hExtStd :
      @Subsingleton (@Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
        (SheafOfModules.unit R) M 1) :=
    Subsingleton.intro fun x y => eChg.injective (hBig.allEq (eChg x) (eChg y))
  let eCoh :
      @Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
          (SheafOfModules.unit R) M 1 ≃
        (Stacks.Cohomology.SiteModules.cohomologyFunctor R 1).obj M :=
    (Stacks.Cohomology.SiteModules.extOneEquivFirstCohomology R M).toEquiv
  have hCohom : Subsingleton
      ((Stacks.Cohomology.SiteModules.cohomologyFunctor R 1).obj M) :=
    Subsingleton.intro fun x y =>
      eCoh.symm.injective (hExtStd.allEq (eCoh.symm x) (eCoh.symm y))
  have hExtStd' :
      @Subsingleton (@Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
        (SheafOfModules.unit R) M 1) :=
    Subsingleton.intro fun x y => eCoh.injective (hCohom.allEq (eCoh x) (eCoh y))
  let eHom :
      @Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
          (SheafOfModules.unit R) M 1 ≃
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} R) 0).obj
            (SheafOfModules.unit R) ⟶
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} R) 0).obj M)⟦(1 : ℤ)⟧) :=
    @CategoryTheory.Abelian.Ext.homEquiv _ _ _
      (HasExt.standard (SheafOfModules.{u + 1} R))
      (SheafOfModules.unit R) M _ 1
  exact Subsingleton.intro fun x y =>
    eHom.symm.injective (hExtStd'.allEq (eHom.symm x) (eHom.symm y))

end HodgeAtoms.Stack

