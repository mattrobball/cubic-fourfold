module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.etale_geometric_direct_image_map_apply

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

/-- On a section pair, the underlying adjoint mate applies the module map to
the value of the underlying unit section. -/
@[blueprint "etale_module_mate_section"]
theorem etaleModuleMate_section
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing X'.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (a : (Sheaf.modulePullback R T η).obj M ⟶ N)
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (x : (U.obj M).obj.obj (op V))
      (s : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
      (((Sheaf.modulePullbackMateOnTypes η M N a).hom.app (op V) x).hom.app (op W) s) =
        (a.val.app (op W)).hom (((Sheaf.modulePullbackUnitOnTypes η M).hom.app (op V) x).hom.app (op W) s) := by
  intro R T η U a V W x s
  let t : ((Sheaf.moduleDirectImage η).obj ((Sheaf.modulePullback R T η).obj M)).val.obj (op V) :=
    (Sheaf.modulePullbackUnitOnTypes η M).hom.app (op V) x
  have hm := Sheaf.modulePullbackMateOnTypes_section η M N a (op V) x
  have hp := congrArg (fun k => k.hom.app (op W) s) hm
  have hd := inducedEtaleGeometricDirectImage_moduleMap_section g hX hX' a V W t s
  exact hp.trans hd
end HodgeAtoms.Stack
