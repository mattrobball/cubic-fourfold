module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.representative

/-!
# Values of objects of the Picard stack of a representing complex

The map from the Picard stack of a complex to the derived Picard stack of an object which it
represents acts on classes through the cycles of the complex in degree one.
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a map `ψ` from the image of a complex `K` in the derived category to `P` there is a map from
the cokernel of the truncated arrow of `K` to the homology of `P` in degree one which sends a cycle to
the image of its class under `ψ`; it is the identification of the cokernel with the homology of `K`,
followed by `ψ`. -/
theorem exists_truncationCokernel_desc {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (K : CochainComplex B ℤ) {P : DerivedCategory B} (ψ : DerivedCategory.Q.obj K ⟶ P) :
    ∃ γ : cokernel ((goodTruncationArrow B).obj K).hom ⟶
        (DerivedCategory.homologyFunctor B 1).obj P,
      γ = (truncationCokernelIso K).hom ≫ (DerivedCategory.homologyFunctor B 1).map ψ ∧
      cokernel.π ((goodTruncationArrow B).obj K).hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫
          (DerivedCategory.homologyFunctor B 1).map ψ :=
  ⟨_, rfl, (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (DerivedCategory.homologyFunctor B 1).map ψ) (cokernel_π_truncationCokernelIso K))⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Let `ψ` be a map from the image of a complex `K` in the derived category to `P`, and `c : P ⟶ P'`.
The class of the image of an object `x` of the Picard stack of `K` under the map which a derived Picard
assignment gives for `ψ`, followed by `c`, is the value of `x` under the identification of the cokernel
of the truncated arrow of `K` with the homology of `K`, followed by `ψ` and `c`. -/
theorem derivedPicardStackClass_of_representative_comp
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
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ⟶ P)
    (c : P ⟶ P') {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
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
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c).hom.app (op U)
        (derivedPicardStackClass P hP U ((α.app ⟨op U⟩).toFunctor.obj x)) = (by
      with_reducible
        exact diagramValue hK
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c)) U x) := by
  have e₁ : ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ) ≫
          (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c =
      (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c) :=
    (Category.assoc _ _ _).trans (congrArg _
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map_comp _ _).symm)
  have h₁ := derivedPicardStackClass_of_representative hAssign K ψ hK hP α hα U x
  have h₂ := congrArg (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
    c).hom.app (op U)) h₁
  with_reducible
    exact h₂.trans ((diagramValue_comp hK _ _ U x).trans
      (congrArg (fun γ => diagramValue hK γ U x) e₁))

end HodgeAtoms.Stack
