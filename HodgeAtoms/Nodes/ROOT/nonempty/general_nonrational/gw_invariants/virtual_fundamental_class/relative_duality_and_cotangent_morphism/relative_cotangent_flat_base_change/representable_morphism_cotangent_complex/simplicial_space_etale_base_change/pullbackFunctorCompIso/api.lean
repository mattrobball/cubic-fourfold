module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

/-- The pasting comparison of iterated base changes is the identity on the index. -/
@[blueprint "simplicial_space_etale_pullback_functor_comp_iso_hom_app_right"]
theorem pullbackFunctorCompIso_hom_app_right
    {C : Type v} [Category.{w} C]
    {X Y Z : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (b : Z ⟶ X)
    (U : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctorCompIso a b).hom.app U).hom.right = 𝟙 U.obj.right := by
  rfl

/-- On étale objects, the pasting comparison of iterated base changes is the pullback pasting
isomorphism. -/
@[blueprint "simplicial_space_etale_pullback_functor_comp_iso_hom_app_left"]
theorem pullbackFunctorCompIso_hom_app_left
    {C : Type v} [Category.{w} C]
    {X Y Z : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (b : Z ⟶ X)
    (U : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctorCompIso a b).hom.app U).hom.left.hom =
      (pullbackRightPullbackFstIso (a.app U.obj.right).hom U.obj.hom.hom
        (b.app U.obj.right).hom).hom := by
  rfl

/-- Base change of a morphism of étale objects commutes with the second pullback projection. -/
@[blueprint "simplicial_space_etale_pullback_functor_map_left_snd"]
theorem pullbackFunctor_map_left_snd
    {C : Type v} [Category.{w} C]
    {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    {U V : SimplicialSpaceEtaleSite Y} (s : U ⟶ V) :
    ((pullbackFunctor a).map s).hom.left.hom ≫ pullback.snd (a.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (a.app U.obj.right).hom U.obj.hom.hom ≫ s.hom.left.hom := by
  exact pullback.lift_snd _ _ _

/-- The structure map of a base-changed étale object is the first pullback projection. -/
@[blueprint "simplicial_space_etale_pullback_functor_obj_hom"]
theorem pullbackFunctor_obj_hom
    {C : Type v} [Category.{w} C]
    {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (U : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctor a).obj U).obj.hom.hom = pullback.fst (a.app U.obj.right).hom U.obj.hom.hom := by
  rfl

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite

end
