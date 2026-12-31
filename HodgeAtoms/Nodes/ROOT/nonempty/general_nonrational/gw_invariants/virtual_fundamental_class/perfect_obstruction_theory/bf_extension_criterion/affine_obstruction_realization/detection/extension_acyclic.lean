module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_scheme_stack_acyclic
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject

public section
open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

theorem affineObstruction_extension_acyclic
    (U : Scheme.{u}) [IsAffine U]
    (M : DifferentialStackModules (schemeStack U))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)) M) :
    letI : HasExt.{u+1} (Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor)
        AddCommGrpCat.{u+1}) :=
      Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u+1,u+1,u+1}
        (J := etaleTopology (schemeStack U).toSchPseudofunctor)
    Subsingleton (((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))).obj M).H'
          1 (schemeEtaleObj U (𝟙 U))) := by
  let J := etaleTopology (schemeStack U).toSchPseudofunctor
  let _ : HasExt.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u+1,u+1,u+1} (J := J)
  have h := subsingleton_sheafH_schemeStack_of_isAffine U M hM 1 (by decide)
  let e := Stacks.Cohomology.TerminalCohomology.h'AddEquivH.{u+1,u+1,u+1} J
    ((SheafOfModules.toSheaf
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))).obj M)
    1 _ (schemeStackIdIsTerminal U)
  exact ⟨fun x y => e.injective (h.allEq _ _)⟩

end HodgeAtoms.Stack
