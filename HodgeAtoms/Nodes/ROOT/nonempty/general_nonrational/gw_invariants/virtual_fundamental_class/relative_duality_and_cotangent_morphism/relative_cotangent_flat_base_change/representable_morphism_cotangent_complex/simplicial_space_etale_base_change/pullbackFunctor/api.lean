module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

/-- The first projection of the base change of a site morphism. -/
theorem pullbackFunctor_map_left_fst
    {C : Type v} [Category.{w} C] {X Y : Cᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) {U V : SimplicialSpaceEtaleSite Y} (s : U ⟶ V) :
    ((pullbackFunctor a).map s).hom.left.hom ≫ pullback.fst (a.app V.obj.right).hom V.obj.hom.hom =
      pullback.fst (a.app U.obj.right).hom U.obj.hom.hom ≫ (X.map s.hom.right).hom := by
  have hw := congrArg (fun f => f.hom) (((pullbackFunctor a).map s).hom.w)
  change ((pullbackFunctor a).map s).hom.left.hom ≫ ((pullbackFunctor a).obj V).obj.hom.hom =
    ((pullbackFunctor a).obj U).obj.hom.hom ≫ (X.map s.hom.right).hom at hw
  rw [pullbackFunctor_obj_hom, pullbackFunctor_obj_hom] at hw
  exact hw

/-- Transport of a base-changed object preserves its first projection. -/
theorem pullbackFunctor_transport_fst
    {C : Type v} [Category.{w} C] {X Y : Cᵒᵖ ⥤ AlgSpace.{u}}
    {a b : X ⟶ Y} (h : a = b) (U : SimplicialSpaceEtaleSite Y) :
    ((eqToIso (congrArg pullbackFunctor h)).hom.app U).hom.left.hom ≫
        ((pullbackFunctor b).obj U).obj.hom.hom = ((pullbackFunctor a).obj U).obj.hom.hom := by
  cases h
  simp

/-- Transport of a base-changed object preserves its second projection. -/
theorem pullbackFunctor_transport_snd
    {C : Type v} [Category.{w} C] {X Y : Cᵒᵖ ⥤ AlgSpace.{u}}
    {a b : X ⟶ Y} (h : a = b) (U : SimplicialSpaceEtaleSite Y) :
    ((eqToIso (congrArg pullbackFunctor h)).hom.app U).hom.left.hom ≫
        pullback.snd (b.app U.obj.right).hom U.obj.hom.hom =
      pullback.snd (a.app U.obj.right).hom U.obj.hom.hom := by
  cases h
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- Transport of a base-changed object acts trivially on its index. -/
theorem pullbackFunctor_transport_right
    {C : Type v} [Category.{w} C] {X Y : Cᵒᵖ ⥤ AlgSpace.{u}}
    {a b : X ⟶ Y} (h : a = b) (U : SimplicialSpaceEtaleSite Y) :
    ((eqToIso (congrArg pullbackFunctor h)).hom.app U).hom.right = 𝟙 U.obj.right := by
  cases h
  change 𝟙 U.obj.right = 𝟙 U.obj.right
  rfl

local notation "P" => pullbackFunctor
local notation "C" => pullbackFunctorCompIso

/-- Projection formula for a site pullback composition comparison. -/
theorem pullbackFunctor_map_compIso_fst {K : Type v} [Category.{w} K]
    {A B D S : Kᵒᵖ ⥤ AlgSpace.{u}} (dA : A ⟶ S) (p : B ⟶ A)
    (p' : D ⟶ B) (V : SimplicialSpaceEtaleSite S) : ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) := by
  have ht := pullbackFunctor_map_left_fst p' ((C dA p).hom.app V)
  rw [pullbackFunctorCompIso_hom_app_right] at ht
  have hid : (D.map (𝟙 V.obj.right)).hom = 𝟙 _ := by
    exact congrArg (fun f => f.hom) (D.map_id V.obj.right)
  change ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
    pullback.fst (p'.app V.obj.right).hom
      (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
    pullback.fst (p'.app V.obj.right).hom
      (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) ≫
      (D.map (𝟙 V.obj.right)).hom at ht
  rw [hid, Category.comp_id] at ht
  exact ht

/-- Projection formula for a site pullback composition comparison. -/
theorem pullbackFunctor_compIso_outer_fst {K : Type v} [Category.{w} K]
    {A B D S : Kᵒᵖ ⥤ AlgSpace.{u}} (dA : A ⟶ S) (p : B ⟶ A)
    (p' : D ⟶ B) (V : SimplicialSpaceEtaleSite S) : (pullbackRightPullbackFstIso (p.app ((P dA).obj V).obj.right).hom
      ((P dA).obj V).obj.hom.hom (p'.app ((P dA).obj V).obj.right).hom).hom ≫
      pullback.fst ((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom)
        (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) =
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) := by
  exact pullbackRightPullbackFstIso_hom_fst (p.app V.obj.right).hom
    (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) (p'.app V.obj.right).hom

/-- Projection formula for a site pullback composition comparison. -/
theorem pullbackFunctor_map_compIso_snd {K : Type v} [Category.{w} K]
    {A B D S : Kᵒᵖ ⥤ AlgSpace.{u}} (dA : A ⟶ S) (p : B ⟶ A)
    (p' : D ⟶ B) (V : SimplicialSpaceEtaleSite S) : ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) ≫
      (pullbackRightPullbackFstIso (dA.app V.obj.right).hom V.obj.hom.hom
        (p.app V.obj.right).hom).hom := by
  have ht := pullbackFunctor_map_left_snd p' ((C dA p).hom.app V)
  rw [pullbackFunctorCompIso_hom_app_left] at ht
  change ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) ≫
      (pullbackRightPullbackFstIso (dA.app V.obj.right).hom V.obj.hom.hom
        (p.app V.obj.right).hom).hom at ht
  exact ht

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
end
