module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

/-- On an étale section pair, the geometric direct image of an underlying
module map applies that map to the value of the input section. -/
@[blueprint "induced_etale_geometric_direct_image_module_map_section"]
theorem inducedEtaleGeometricDirectImage_moduleMap_section
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
      (op V))
    (s : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let U := SheafOfModules.toSheaf _ ⋙ sheafCompose (etaleTopology X'.toSchPseudofunctor)
      (forget AddCommGrpCat.{u + 1})
    (((η.geometric.R.map (U.map c)).hom.app (op V) t).hom.app (op W) s) =
      (c.val.app (op W)).hom (t.hom.app (op W) s) := by
  intro η U
  have hp := inducedEtaleDirectImage_map_apply g hX hX' c V t
  have h1 := congrArg (fun k => k.hom.app (op W) s) hp
  have hm := Sheaf.moduleDirectImage_map_app η c (op V) t
  have h2 := congrArg (fun k => k.hom.app (op W) s) hm
  simp only [NatTrans.comp_app, types_comp_apply] at h1
  exact h2.symm.trans h1
end HodgeAtoms.Stack
