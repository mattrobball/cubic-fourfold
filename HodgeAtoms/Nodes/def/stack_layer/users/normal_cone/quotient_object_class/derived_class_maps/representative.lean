module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# The class of an object of the Picard stack of a representing complex

The map from the Picard stack of a complex to the derived Picard stack of an object which the complex
represents takes an object to the image of its class in the homology of the complex.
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

omit [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})] in
/-- A map of sheaves takes the value of an object under `γ` to its value under the composite. -/
theorem diagramValue_comp {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J a).diagram) {F F' : Sheaf J AddCommGrpCat.{w}}
    (γ : cokernel a.hom ⟶ F) (δ : F ⟶ F') (U : C) (x : Pic.obj ⟨op U⟩) :
    δ.hom.app (op U) (diagramValue hP γ U x) = diagramValue hP (γ ≫ δ) U x := by
  subst hP
  exact (congrArg (δ.hom.app (op U)) (diagramValue_rfl γ U x)).trans
    ((quotientObjectValue_comp γ δ U x).symm.trans (diagramValue_rfl (γ ≫ δ) U x).symm)

/-- Let `ψ` be a map from the image of a complex `K` in the derived category to `P`. The map from the
Picard stack of `K` to that of `P` which a derived Picard assignment gives for `ψ` takes an object to
the image of its class under the identification of the cokernel of the truncated arrow of `K` with the
homology of `K` in degree one, followed by `ψ`. -/
theorem derivedPicardStackClass_of_representative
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
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ⟶ P)
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hK : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K)).diagram)
    (hP : Pic' = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (α : Pic ⟶ Pic')
    (hα : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans) (U : C)
    (x : Pic.obj ⟨op U⟩) :
    derivedPicardStackClass P hP U ((α.app ⟨op U⟩).toFunctor.obj x) = (by
      with_reducible
        exact diagramValue hK
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ) U x) := by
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
  have hα' : HEq α (maps ((Iso.refl (DerivedCategory.Q.obj K)).hom ≫ ψ ≫
      (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans := by
    have e : (Iso.refl (DerivedCategory.Q.obj K)).hom ≫ ψ ≫
        (DerivedCategory.Q.objObjPreimageIso P).inv =
          ψ ≫ (DerivedCategory.Q.objObjPreimageIso P).inv := Category.id_comp _
    rw [e]
    exact hα
  have h₀ : ∀ y : Pic'.obj ⟨op U⟩, derivedPicardStackClass P hP U y = (by
      with_reducible
        exact diagramValue hP
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w})
              (DerivedCategory.Q.objPreimage P)).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
              (DerivedCategory.Q.objObjPreimageIso P).hom) U y) := by
    intro y
    refine (derivedPicardStackClass_eq P hP U y).trans ?_
    with_reducible
      exact congrArg (fun γ => diagramValue hP γ U y)
        (truncationCokernelMap_eq (A := Sheaf J AddCommGrpCat.{w}) (DerivedCategory.Q.objPreimage P)
          (DerivedCategory.Q.objObjPreimageIso P))
  refine (h₀ _).trans ?_
  have e₁ : ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (Iso.refl (DerivedCategory.Q.obj K)).hom) ≫
          (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ =
      (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ :=
    (Category.assoc _ _ _).trans (congrArg _
      ((congrArg (· ≫ _) ((DerivedCategory.homologyFunctor
        (Sheaf J AddCommGrpCat.{w}) 1).map_id _)).trans (Category.id_comp _)))
  with_reducible
    exact (diagramValue_map hAssign
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1)
      (fun K => (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom)
      (fun f => truncationCokernelIso_naturality (A := Sheaf J AddCommGrpCat.{w}) f) hL
      (Iso.refl (DerivedCategory.Q.obj K)) (DerivedCategory.Q.objObjPreimageIso P) ψ hK hP α
      hα' U x).trans ((diagramValue_comp hK _ _ U x).trans
        (congrArg (fun γ => diagramValue hK γ U x) e₁))

end HodgeAtoms.Stack
