module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

theorem pullbackFunctorCompIso_inv_app
    {C : Type v} [Category.{w} C]
    {X Y Z : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (b : Z ⟶ X)
    (U : SimplicialSpaceEtaleSite Y) :
    (pullbackFunctorCompIso a b).inv.app U = (pullbackCompIsoApp a b U).inv := by
  rfl

theorem structurePresheafMap_app
    {C : Type v} [Category.{w} C]
    {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (U : (SimplicialSpaceEtaleSite Y)ᵒᵖ) :
    (structurePresheafMap a).app U =
      CommRingCat.ofHom
        (globalFunctionsMap (pullback.snd (a.app U.unop.obj.right).hom U.unop.obj.hom.hom)) := by
  rfl

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
