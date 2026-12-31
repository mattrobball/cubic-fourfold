module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.diagram_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.derived
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Derived maps act on degree-one homology classes

The map between derived Picard stacks assigned to a morphism of the derived category of abelian
sheaves acts on the classes of objects by the effect of the morphism on homology in degree one.
-/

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

/-- The class in the homology in degree one of `P` of an object of a stack equal to the quotient
stack of the good truncation of the chosen complex representing `P`. -/
noncomputable def derivedPicardStackClass (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (h : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram) (U : C)
    (x : Pic.obj ⟨op U⟩) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U) := by
  with_reducible
    exact diagramValue h
      ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w})
          (DerivedCategory.Q.objPreimage P)).hom ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (DerivedCategory.Q.objObjPreimageIso P).hom) U x

/-- The class of an object is its value under the identification of the cokernel of the truncated
arrow with the homology in degree one. -/
theorem derivedPicardStackClass_eq (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (h : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram) (U : C)
    (x : Pic.obj ⟨op U⟩) :
    derivedPicardStackClass P h U x = (by
      with_reducible
        exact diagramValue h
          (truncationCokernelMap (A := Sheaf J AddCommGrpCat.{w})
            (DerivedCategory.Q.objPreimage P) (DerivedCategory.Q.objObjPreimageIso P)) U x) := by
  delta derivedPicardStackClass
  with_reducible
    exact congrArg (fun γ => diagramValue h γ U x)
      (truncationCokernelMap_eq (A := Sheaf J AddCommGrpCat.{w}) (DerivedCategory.Q.objPreimage P)
        (DerivedCategory.Q.objObjPreimageIso P)).symm

/-- For a derived Picard assignment, a map between stacks equal to the Picard stacks of two objects
of the derived category which is, up to these equalities, the map assigned to `ψ` acts on classes by
the effect of `ψ` on homology in degree one. -/
theorem derivedPicardStackClass_map
    {Dg : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Cᵒᵖ}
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
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (hP' : Pic' = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P'))).diagram)
    (α : Pic ⟶ Pic')
    (hα : HEq α (maps ((DerivedCategory.Q.objObjPreimageIso P).hom ≫ ψ ≫
      (DerivedCategory.Q.objObjPreimageIso P').inv)).toStrongTrans) (U : C)
    (x : Pic.obj ⟨op U⟩) :
    derivedPicardStackClass P' hP' U ((α.app ⟨op U⟩).toFunctor.obj x) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ).hom.app (op U)
        (derivedPicardStackClass P hP U x) := by
  have hL : ∀ {K K' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _}
      (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K'),
      ∃ (M : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
        (g : K ⟶ M) (s : K' ⟶ M), IsIso (DerivedCategory.Q.map s) ∧
          φ ≫ DerivedCategory.Q.map s = DerivedCategory.Q.map g := by
    intro K K' φ
    obtain ⟨M, g, s, hs, e⟩ := DerivedCategory.left_fac φ
    exact ⟨M, g, s, hs, by rw [e, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  delta derivedPicardStackClass
  with_reducible
    exact diagramValue_map hAssign
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1)
      (fun K => (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom)
      (fun f => truncationCokernelIso_naturality (A := Sheaf J AddCommGrpCat.{w}) f) hL
      (DerivedCategory.Q.objObjPreimageIso P) (DerivedCategory.Q.objObjPreimageIso P') ψ hP hP' α
      hα U x

end HodgeAtoms.Stack
