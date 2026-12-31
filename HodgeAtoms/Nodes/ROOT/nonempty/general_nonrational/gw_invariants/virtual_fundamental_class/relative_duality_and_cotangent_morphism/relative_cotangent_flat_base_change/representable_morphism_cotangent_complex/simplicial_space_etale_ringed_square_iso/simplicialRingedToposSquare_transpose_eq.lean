module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedComp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u

section RingedSquareHelper

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialRingedToposSquare_transpose_eq
    {X' X S' S : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p : X' ⟶ X) (d : X ⟶ S) (d' : X' ⟶ S') (q : S' ⟶ S) (w : p ≫ d = d' ≫ q) :
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology S) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology X') (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let US := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology S)).functor ⋙
      CommRingObjCat.forget _
    let UX' := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology X')).functor ⋙
      CommRingObjCat.forget _
    let f₁ := (Ringed d).comp (Ringed p)
    let f₂ := (Ringed q).comp (Ringed d')
    let β₁ := @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1
    let β₂ := @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1
    let b : f₁.geometric.R ≅ f₂.geometric.R :=
      β₁ ≪≫ eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫ β₂.symm
    let RS := SimplicialSpaceEtaleSite.structureSheaf S
    let RX' := SimplicialSpaceEtaleSite.structureSheaf X'
    f₂.geometric.adj.homEquiv (US.obj RS) (UX'.obj RX')
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₂.geometric).hom.app RS ≫
        UX'.map f₂.structureMap) ≫ b.inv.app (UX'.obj RX') =
    f₁.geometric.adj.homEquiv (US.obj RS) (UX'.obj RX')
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₁.geometric).hom.app RS ≫
        UX'.map f₁.structureMap) := by
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology S) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology X') (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let US := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology S)).functor ⋙
    CommRingObjCat.forget _
  let UX' := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology X')).functor ⋙
    CommRingObjCat.forget _
  let RS := SimplicialSpaceEtaleSite.structureSheaf S
  let RX' := SimplicialSpaceEtaleSite.structureSheaf X'
  ext U x
  have h1 := simplicialRingedComp_eval d p U x
  have h2 := simplicialRingedComp_eval q d' U x
  have hpd := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (simplicialStructureSheafMap_comp p d)) U) x
  have hqd' := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (simplicialStructureSheafMap_comp d' q)) U) x
  have htrans : ∀ {m₁ m₂ : X' ⟶ S} (hm : m₁ = m₂) (y : RX'.obj.obj (op (SimplicialSpaceEtaleSite.pullbackObj m₂ U.unop))),
      ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) hm)).inv.app (UX'.obj RX')).hom.app U y =
        (eqToHom (congrArg (fun m => RX'.obj.obj (op (SimplicialSpaceEtaleSite.pullbackObj m U.unop))) hm.symm)) y := by
    intro m₁ m₂ hm y
    subst hm
    rfl
  have hwmap : ∀ {m₁ m₂ : X' ⟶ S} (hm : m₁ = m₂),
      (eqToHom (congrArg (fun m => RX'.obj.obj (op (SimplicialSpaceEtaleSite.pullbackObj m U.unop))) hm.symm))
        (((simplicialStructureSheafMap m₂).hom.app U) x) =
        ((simplicialStructureSheafMap m₁).hom.app U) x := by
    intro m₁ m₂ hm
    subst hm
    rfl
  change (RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p).hom.app U.unop).op)
      (((eqToIso (congrArg (fun m => (Ringed m).geometric.R) w)).inv.app (UX'.obj RX')).hom.app U
        ((RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d').inv.app U.unop).op)
          ((((((Ringed q).comp (Ringed d')).geometric.adj.homEquiv (US.obj RS) (UX'.obj RX')
            ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification ((Ringed q).comp (Ringed d')).geometric).hom.app RS ≫
              UX'.map ((Ringed q).comp (Ringed d')).structureMap)).hom.app U) x)))) =
    ((((((Ringed d).comp (Ringed p)).geometric.adj.homEquiv (US.obj RS) (UX'.obj RX')
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification ((Ringed d).comp (Ringed p)).geometric).hom.app RS ≫
        UX'.map ((Ringed d).comp (Ringed p)).structureMap)).hom.app U) x))
  rw [h1, h2]
  change (RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p).inv.app U.unop).op)
      (((simplicialStructureSheafMap p).hom.app (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)))
        (((simplicialStructureSheafMap d).hom.app U) x)) =
    ((simplicialStructureSheafMap (p ≫ d)).hom.app U) x at hpd
  change (RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d').inv.app U.unop).op)
      (((simplicialStructureSheafMap d').hom.app (op (SimplicialSpaceEtaleSite.pullbackObj q U.unop)))
        (((simplicialStructureSheafMap q).hom.app U) x)) =
    ((simplicialStructureSheafMap (d' ≫ q)).hom.app U) x at hqd'
  rw [hqd', htrans w, hwmap w, ← hpd]
  have hcomp_iso :
      (RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p).inv.app U.unop).op) ≫
        (RX'.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p).hom.app U.unop).op) = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom hcomp_iso _

end RingedSquareHelper

end HodgeAtoms.Stack
