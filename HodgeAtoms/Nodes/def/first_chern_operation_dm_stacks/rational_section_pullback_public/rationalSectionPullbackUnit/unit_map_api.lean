module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
namespace HodgeAtoms.Stack
universe u

/-- The two scalar-extension units agree on every inverse-image section. -/
@[blueprint "rational_section_pullback_unit_underlying_section"]
theorem rationalSectionPullbackUnit_underlyingSection
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let η := inducedEtaleRingedToposMorphism φ hY hX
    let M := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L
    ∀ (x : (η.geometric.L.obj ((SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)).obj.obj (op W)),
    HEq ((Sheaf.modulePullbackUnitUnderlyingMap η M).hom.app (op W) x)
      ((rationalSectionPullbackUnit φ hX hY L).app (op W) x) := by
  intro η M x
  rw [rationalSectionPullbackUnit_eq]
  simp only [Sheaf.modulePullbackUnitUnderlyingMap_apply]
  rfl
end HodgeAtoms.Stack
