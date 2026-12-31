module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_value
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.representative_value

/-!
# The class of an object after two maps of derived Picard stacks
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The values of the sections of a sheaf under two equal composites of maps of sheaves agree. -/
theorem homology_square_app {E : Type*} [Category* E] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (H : E ⥤ Sheaf J AddCommGrpCat.{w}) {a b c d : E} {f : a ⟶ b}
    {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d} (e : f ≫ g = h ≫ k) (U : C) (x : (H.obj a).obj.obj (op U)) :
    (H.map g).hom.app (op U) ((H.map f).hom.app (op U) x) =
      (H.map k).hom.app (op U) ((H.map h).hom.app (op U) x) := by
  have e' : H.map f ≫ H.map g = H.map h ≫ H.map k :=
    (H.map_comp _ _).symm.trans ((congrArg H.map e).trans (H.map_comp _ _))
  exact congrArg (fun m : H.obj a ⟶ H.obj d => m.hom.app (op U) x) e'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Let `ψ` be a map from the image of a complex `K` in the derived category to `P`, and let `m`, `c`, `c'`
and `m'` be the sides of a commutative square from `P` to `M'`. Let `x` be an object of the Picard stack of `K`.
Carry it to the derived Picard stack of `P` by the map assigned to `ψ`, and on to that of `M` by the map assigned to
`m`. The class of the result, followed by `c'`, is the value of `x` under the map which sends a cycle to its class
followed by `ψ` and `c`, followed by `m'`. -/
theorem derivedPicardStackClass_comp_eq_quotientObjectValue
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
    {Dg' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Cᵒᵖ}
    {h' : ∀ K, (Dg' K).Transition}
    {maps' : PicardStackDiagram.LocalizedMaps Dg' h'
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    {chain' : ∀ {K L}, (K ⟶ L) → (Dg' K).Hom (Dg' L) (h' K) (h' L)}
    (hAssign' : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      DerivedCategory.Q Dg' h' (@maps') (@chain'))
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    {P M P' M' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ⟶ P) (m : P ⟶ M) (c : P ⟶ P')
    (c' : M ⟶ M') (m' : P' ⟶ M') (hsq : m ≫ c' = c ≫ m')
    {Pic PicM : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (hM : PicM = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage M))).diagram)
    (α : picardStackOfComplex J K ⟶ Pic)
    (hα : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans)
    (α' : Pic ⟶ PicM)
    (hα' : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso P).hom ≫ m ≫
      (DerivedCategory.Q.objObjPreimageIso M).inv)).toStrongTrans) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U)
    (γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P')
    (hγ : cokernel.π ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ≫ γ =
      derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ c)) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c').hom.app (op U) (derivedPicardStackClass M hM U
        ((α'.app ⟨op U⟩).toFunctor.obj ((α.app ⟨op U⟩).toFunctor.obj x))) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map m').hom.app (op U) (quotientObjectValue γ U x) := by
  have h₁ := derivedPicardStackClass_map hAssign' m hP hM α' hα' U ((α.app ⟨op U⟩).toFunctor.obj x)
  have h₂ := derivedPicardStackClass_eq_quotientObjectValue hAssign K ψ c hP α hα U x γ hγ
  exact (congrArg (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map c').hom.app (op U)) h₁).trans
    ((homology_square_app (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1) hsq U _).trans (congrArg (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map m').hom.app (op U)) h₂))

/-- Let `G` be a functor to the derived category of sheaves, let `ψ` be a map from the image of a complex `K`
to `G(P)`, and let `m`, `c`, `c'` and `m'` be the sides of a commutative square from `P` to `M'`. Let `x` be an
object of the Picard stack of `K` which has the value `z` under every map from the cokernel of the truncated arrow
of `K` which sends a cycle to its class followed by `ψ` and `G(c)`. Carry `x` to the derived Picard stack of `G(P)`
by the map assigned to `ψ`, and on to that of `G(M)` by the map assigned to `G(m)`. The class of the result,
followed by `G(c')`, is the image of `z` under `G(m')`. -/
theorem derivedPicardStackClass_comp_of_value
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
    {Dg' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Cᵒᵖ}
    {h' : ∀ K, (Dg' K).Transition}
    {maps' : PicardStackDiagram.LocalizedMaps Dg' h'
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    {chain' : ∀ {K L}, (K ⟶ L) → (Dg' K).Hom (Dg' L) (h' K) (h' L)}
    (hAssign' : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      DerivedCategory.Q Dg' h' (@maps') (@chain'))
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    {E : Type*} [Category* E] (G : E ⥤ DerivedCategory (Sheaf J AddCommGrpCat.{w})) {P M P' M' : E}
    (ψ : DerivedCategory.Q.obj K ⟶ G.obj P) (m : P ⟶ M) (c : P ⟶ P') (c' : M ⟶ M') (m' : P' ⟶ M')
    (hsq : m ≫ c' = c ≫ m')
    {Pic PicM : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (G.obj P)))).diagram)
    (hM : PicM = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (G.obj M)))).diagram)
    (α : picardStackOfComplex J K ⟶ Pic)
    (hα : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso (G.obj P)).inv)).toStrongTrans)
    (α' : Pic ⟶ PicM)
    (hα' : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso (G.obj P)).hom ≫ G.map m ≫
      (DerivedCategory.Q.objObjPreimageIso (G.obj M)).inv)).toStrongTrans) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U)
    (z : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P')).obj.obj (op U))
    (hz : ∀ γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P'),
      cokernel.π ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (ψ ≫ G.map c) →
      quotientObjectValue γ U x = z) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map c')).hom.app (op U) (derivedPicardStackClass (G.obj M) hM U
        ((α'.app ⟨op U⟩).toFunctor.obj ((α.app ⟨op U⟩).toFunctor.obj x))) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map m')).hom.app (op U) z := by
  refine (exists_truncationCokernel_desc K (ψ ≫ G.map c)).elim fun γ hγ => ?_
  have hsq' : G.map m ≫ G.map c' = G.map c ≫ G.map m' :=
    (G.map_comp _ _).symm.trans ((congrArg G.map hsq).trans (G.map_comp _ _))
  exact (derivedPicardStackClass_comp_eq_quotientObjectValue hAssign hAssign' K ψ (G.map m) (G.map c)
    (G.map c') (G.map m') hsq' hP hM α hα α' hα' U x γ hγ.2).trans
      (congrArg (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map m')).hom.app (op U)) (hz γ hγ.2))

end HodgeAtoms.Stack
