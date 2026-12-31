module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Transport of Picard point classes along the map assigned to a map of derived
objects: the class of the transported point is the image of the class under the
map on first homology. -/
theorem picardPointClass_map
    {Dg : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
    {h : ∀ K, (Dg K).Transition}
    {maps : PicardStackDiagram.LocalizedMaps Dg h
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    {chain : ∀ {K L}, (K ⟶ L) → (Dg K).Hom (Dg L) (h K) (h L)}
    (hAssign : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      DerivedCategory.Q Dg h (@maps) (@chain))
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : P ⟶ P')
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hPic : IsPicardStackOf P Pic) (hPic' : IsPicardStackOf P' Pic')
    (α : Pic ⟶ Pic')
    (hα : HEq α (maps ((DerivedCategory.Q.objObjPreimageIso P).hom ≫ ψ ≫
      (DerivedCategory.Q.objObjPreimageIso P').inv)).toStrongTrans)
    (z : Pic.CoGrothendieck) :
    picardPointClass P' hPic' ((Pseudofunctor.CoGrothendieck.map α).obj z) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ).hom.app
        (op z.base) (picardPointClass P hPic z) := by
  rw [picardPointClass_eq, picardPointClass_eq]
  exact derivedPicardStackClass_map hAssign ψ
    ((isPicardStackOf_iff P Pic).1 hPic) ((isPicardStackOf_iff P' Pic').1 hPic')
    α hα z.base z.fiber

/-- Representability of a first homology section by a Picard point over a test
object transports along an isomorphism of derived objects, with the section
carried by the induced map on homology. -/
theorem exists_picardPointClass_map_iso_iff
    {Dg : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
    {h : ∀ K, (Dg K).Transition}
    {maps : PicardStackDiagram.LocalizedMaps Dg h
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    {chain : ∀ {K L}, (K ⟶ L) → (Dg K).Hom (Dg L) (h K) (h L)}
    (hAssign : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      DerivedCategory.Q Dg h (@maps) (@chain))
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : P ≅ P')
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hPic : IsPicardStackOf P Pic) (hPic' : IsPicardStackOf P' Pic')
    (α : Pic ⟶ Pic')
    (hα : HEq α (maps ((DerivedCategory.Q.objObjPreimageIso P).hom ≫ ψ.hom ≫
      (DerivedCategory.Q.objObjPreimageIso P').inv)).toStrongTrans)
    (α' : Pic' ⟶ Pic)
    (hα' : HEq α' (maps ((DerivedCategory.Q.objObjPreimageIso P').hom ≫ ψ.inv ≫
      (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans)
    {U : C} (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
      P).obj.obj (op U)) :
    (∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U,
      picardPointClass P hPic z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
          P).obj.map ρ.hom.op s) ↔
    ∃ z : Pic'.CoGrothendieck, ∃ ρ : z.base ≅ U,
      picardPointClass P' hPic' z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
          P').obj.map ρ.hom.op
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
            ψ.hom).hom.app (op U) s) := by
  constructor
  · rintro ⟨z, ρ, hz⟩
    refine ⟨(Pseudofunctor.CoGrothendieck.map α).obj z, ?_, ?_⟩
    · rw [Pseudofunctor.CoGrothendieck.map_obj_base]
      exact ρ
    · rw [picardPointClass_map hAssign ψ.hom hPic hPic' α hα z, hz]
      exact ConcreteCategory.congr_hom
        (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          ψ.hom).hom.naturality ρ.hom.op) s
  · rintro ⟨z', ρ', hz'⟩
    refine ⟨(Pseudofunctor.CoGrothendieck.map α').obj z', ?_, ?_⟩
    · rw [Pseudofunctor.CoGrothendieck.map_obj_base]
      exact ρ'
    · rw [picardPointClass_map hAssign ψ.inv hPic' hPic α' hα' z', hz']
      have hstep :
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
              ψ.inv).hom.app (op z'.base)
            (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
                P').obj.map ρ'.hom.op
              (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
                  ψ.hom).hom.app (op U) s)) =
            ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
                P).obj.map ρ'.hom.op
              (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
                  ψ.inv).hom.app (op U)
                (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
                    ψ.hom).hom.app (op U) s)) :=
        ConcreteCategory.congr_hom
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
            ψ.inv).hom.naturality ρ'.hom.op)
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
            ψ.hom).hom.app (op U) s)
      rw [hstep]
      have hcomp : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
            ψ.inv).hom.app (op U)
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
            ψ.hom).hom.app (op U) s) = s := by
        have e : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
              ψ.hom) ≫ ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
              ψ.inv) = 𝟙 _ := by
          rw [← (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map_comp,
            Iso.hom_inv_id,
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map_id]
        have happ := congrArg (fun m : ((DerivedCategory.homologyFunctor
              (Sheaf J AddCommGrpCat.{w}) 1).obj P) ⟶
              ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P) =>
            m.hom.app (op U) s) e
        exact happ
      rw [hcomp]
      rfl

end HodgeAtoms.Stack
