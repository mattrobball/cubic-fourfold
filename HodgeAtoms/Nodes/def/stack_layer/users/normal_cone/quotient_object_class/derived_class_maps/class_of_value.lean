module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.representative_value

/-!
# The class of an object from its value on cycles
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

/-- Let `K` be a complex in an abelian category and `K'` the same complex for another structure of zero
morphisms. For a map `ψ` from the image of `K` in the derived category to `P`, a map from the cokernel of the
truncated arrow of `K'` to the homology of `P` in degree one which sends a cycle to the image of its class under
`ψ` is, on the truncated arrow of `K` transported to this structure, the identification of the cokernel with the
homology of `K`, followed by `ψ`. -/
theorem eq_truncationCokernelIso_comp {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (K : @CochainComplex A _ (@Preadditive.preadditiveHasZeroMorphisms A _ (inferInstance : Abelian A).toPreadditive) ℤ _ _)
    {P : DerivedCategory A} (ψ : DerivedCategory.Q.obj K ⟶ P) :
    ∀ (z' : HasZeroMorphisms A) (hk : @HasKernels A _ z') (hc : @HasCokernels A _ z')
      (K' : @CochainComplex A _ z' ℤ _ _) (_ : HEq K K')
      (γ : @cokernel A _ z' _ _ ((@goodTruncationArrow A _ z' hk hc).obj K').hom _ ⟶
        (DerivedCategory.homologyFunctor A 1).obj P)
      (k : @kernel A _ z' _ _ (K'.d 1 2) _ ⟶ (@HomologicalComplex.X ℤ A _ (@Preadditive.preadditiveHasZeroMorphisms A _ (inferInstance : Abelian A).toPreadditive) _ K 1)) (_ : HEq k (@kernel.ι A _ z' _ _ (K'.d 1 2) _))
      (hk0 : _)
      (_ : @cokernel.π A _ z' _ _ ((@goodTruncationArrow A _ z' hk hc).obj K').hom _ ≫ γ =
        (derivedCycleClass K k hk0 ≫ (DerivedCategory.homologyFunctor A 1).map ψ))
      (γ' : @cokernel A _ z' _ _ ((@transportedGoodTruncationArrow A _ (@Preadditive.preadditiveHasZeroMorphisms A _ (inferInstance : Abelian A).toPreadditive) z' hk hc).obj K).hom _ ⟶
        (DerivedCategory.homologyFunctor A 1).obj P) (_ : HEq γ' γ),
      γ' = (@truncationCokernelIso A _ _ _ z' hk hc K).hom ≫ (DerivedCategory.homologyFunctor A 1).map ψ := by
  intro z' hk hc K' hK γ k hkι hk0 hγ γ' hγ'
  obtain rfl : z' = (@Preadditive.preadditiveHasZeroMorphisms A _ (inferInstance : Abelian A).toPreadditive) := Subsingleton.elim _ _
  cases hK
  cases hkι
  cases hγ'
  refine (cancel_epi (cokernel.π ((goodTruncationArrow A).obj K).hom)).1 (hγ.trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (DerivedCategory.homologyFunctor A 1).map ψ)
    (cokernel_π_truncationCokernelIso K))).symm

/-- The value of an object of the Picard stack of a complex, seen as the quotient stack of the truncated
arrow, is its value as an object of this quotient stack. -/
theorem diagramValue_picardStackOfComplex (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    (hK : picardStackOfComplex J K =
      (PicardStackDiagram.ofArrow J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K)).diagram)
    {F : (Sheaf J AddCommGrpCat.{w})} (γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ F) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U) :
    diagramValue (a := (goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K) hK γ U x = quotientObjectValue γ U x := by
  exact diagramValue_rfl _ _ _

/-- Let `ψ` be a map from the image of a complex `K` in the derived category to `P`, let `c : P ⟶ P'`, let `a`
be an arrow equal to the truncated arrow of `K`, and let `γ` be, up to this equality, the identification of the
cokernel with the homology of `K`, followed by `ψ` and `c`. Then the class of the image of an object `x` of the
quotient stack of `a` under the map which a derived Picard assignment gives for `ψ`, followed by `c`, is the value
of `x` under `γ`. -/
theorem derivedPicardStackClass_eq_diagramValue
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
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ⟶ P) (c : P ⟶ P')
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    {a : Arrow (Sheaf J AddCommGrpCat.{w})} (ha : ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K) = a) {Pic₀ : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hK₀ : Pic₀ = (PicardStackDiagram.ofArrow J a).diagram) (α : Pic₀ ⟶ Pic)
    (hα : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans) (U : C)
    (x : Pic₀.obj ⟨op U⟩) (γ : cokernel a.hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P')
    (hγ : ∀ γ' : cokernel ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P', HEq γ' γ →
      γ' = (by
        with_reducible
          exact (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c))) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c).hom.app (op U)
        (derivedPicardStackClass P hP U ((α.app ⟨op U⟩).toFunctor.obj x)) =
      diagramValue hK₀ γ U x := by
  subst ha
  rw [hγ γ HEq.rfl]
  exact derivedPicardStackClass_of_representative_comp hAssign K ψ c hK₀ hP α hα U x

/-- Let `ψ` be a map from the image of a complex `K` in the derived category to `P`, let `c : P ⟶ P'`, and
let `γ` be a map from the cokernel of the truncated arrow of `K` to the homology of `P'` in degree one which sends
a cycle to its class followed by `ψ` and `c`. Then the class of the image of an object `x` of the Picard stack of
`K` under the map which a derived Picard assignment gives for `ψ`, followed by `c`, is the value of `x` under
`γ`. -/
theorem derivedPicardStackClass_eq_quotientObjectValue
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
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ⟶ P) (c : P ⟶ P')
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (α : picardStackOfComplex J K ⟶ Pic)
    (hα : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U)
    (γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P')
    (hγ : cokernel.π ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ≫ γ =
      derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c)) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c).hom.app (op U)
        (derivedPicardStackClass P hP U ((α.app ⟨op U⟩).toFunctor.obj x)) =
      quotientObjectValue γ U x := by
  have ha : ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K) = (goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K := by
    rfl
  have hK : picardStackOfComplex J K =
      (PicardStackDiagram.ofArrow J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K)).diagram := rfl
  have hγ' : ∀ γ' : cokernel ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P', HEq γ' γ →
      γ' = (by
        with_reducible
          exact (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c)) := by
    intro γ' hh
    have h1 := eq_truncationCokernelIso_comp (A := Sheaf J AddCommGrpCat.{w}) K (ψ ≫ c)
    with_reducible_and_instances
      exact h1 _ _ _ K HEq.rfl γ (kernel.ι (K.d 1 2)) HEq.rfl (kernel.condition _) hγ γ' hh
  exact (derivedPicardStackClass_eq_diagramValue hAssign K ψ c hP ha (Pic₀ := picardStackOfComplex J K) hK α hα U x
    γ hγ').trans (diagramValue_picardStackOfComplex K hK γ U x)

end HodgeAtoms.Stack
