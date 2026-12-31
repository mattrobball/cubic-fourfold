module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_composite

/-!
# The class of an object after two maps, for a chosen representing complex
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

set_option backward.isDefEq.respectTransparency false in
/-- The class of an object after two maps of derived Picard stacks, when the first map and the map defining the
value are given by their composites. -/
theorem derivedPicardStackClass_comp_of_value_of_eq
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
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) {E : Type*} [Category* E] (G : E ⥤ DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {P M P' M' : E} (ψ : DerivedCategory.Q.obj K ⟶ G.obj P) (m : P ⟶ M) (c : P ⟶ P') (c' : M ⟶ M')
    (m' : P' ⟶ M') (hsq : m ≫ c' = c ≫ m')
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
    (a : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage (G.obj P)))
    (ha : a = ψ ≫ (DerivedCategory.Q.objObjPreimageIso (G.obj P)).inv) (hα : HEq α (maps a).toStrongTrans)
    (α' : Pic ⟶ PicM)
    (hα' : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso (G.obj P)).hom ≫ G.map m ≫
      (DerivedCategory.Q.objObjPreimageIso (G.obj M)).inv)).toStrongTrans) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U)
    (z : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P')).obj.obj (op U))
    (q : DerivedCategory.Q.obj K ⟶ G.obj P') (hq : q = ψ ≫ G.map c)
    (hz : ∀ γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P'),
      cokernel.π ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map q →
      quotientObjectValue γ U x = z) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map c')).hom.app (op U) (derivedPicardStackClass (G.obj M) hM U
        ((α'.app ⟨op U⟩).toFunctor.obj ((α.app ⟨op U⟩).toFunctor.obj x))) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map m')).hom.app (op U) z := by
  subst ha hq
  exact derivedPicardStackClass_comp_of_value hAssign hAssign' K G ψ m c c' m' hsq hP hM α hα α' hα' U x z hz

set_option backward.isDefEq.respectTransparency false in
/-- Let `G` be a functor from the derived category of an abelian category to that of sheaves of abelian groups,
let `P` be an object of the first derived category, let `K₀` be the chosen complex representing `P`, let `K` be a
complex of sheaves with an isomorphism `κ` with `G(K₀)` in the derived category, and let `m`, `cmp`, `c'` and `m'`
be the sides of a commutative square from `P` to `M'`. Let `x` be an object of the Picard stack of `K` which has
the value `z` under every map from the cokernel of the truncated arrow of `K` which sends a cycle to its class
followed by `κ`, by the chosen identification of `K₀` with `P` and by `cmp`. Carry `x` to the derived Picard stack
of `G(P)` by `κ` and the chosen identification, and on to that of `G(M)` by the map assigned
to `m`. The class of the result, followed by `c'`, is the image of `z` under `m'`. -/
theorem derivedPicardStackClass_of_chosen_value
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
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E] 
    (G : DerivedCategory E ⥤ DerivedCategory (Sheaf J AddCommGrpCat.{w})) (Krep : CochainComplex E ℤ)
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    (κ : DerivedCategory.Q.obj K ≅ G.obj ((DerivedCategory.Q (C := E)).obj Krep))
    {P M P' M' : DerivedCategory E}
    (hRep : Krep = (DerivedCategory.Q (C := E)).objPreimage P)
    (cmp : P ≅ P') (m : P ⟶ M) (c' : M ⟶ M') (m' : P' ⟶ M') (hsq : m ≫ c' = cmp.hom ≫ m')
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
    (hα : HEq α (maps (κ ≪≫
      G.mapIso (eqToIso (congrArg (DerivedCategory.Q (C := E)).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso P) ≪≫
      (DerivedCategory.Q.objObjPreimageIso (G.obj P)).symm).hom).toStrongTrans)
    (α' : Pic ⟶ PicM)
    (hα' : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso (G.obj P)).hom ≫
      G.map m ≫
        (DerivedCategory.Q.objObjPreimageIso (G.obj M)).inv)).toStrongTrans) (U : C)
    (x : sliceQuotientObjects J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom U)
    (z : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P')).obj.obj (op U))
    (hz : ∀ (γ : cokernel ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.obj P'))
        (h : Krep = (DerivedCategory.Q (C := E)).objPreimage P),
      cokernel.π ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫
          (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (κ.hom ≫ G.map
            (eqToIso (congrArg (DerivedCategory.Q (C := E)).obj h) ≪≫
              DerivedCategory.Q.objObjPreimageIso P ≪≫ cmp).hom) →
      quotientObjectValue γ U x = z) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map c')).hom.app (op U)
        (derivedPicardStackClass (G.obj M) hM U
          ((α'.app ⟨op U⟩).toFunctor.obj ((α.app ⟨op U⟩).toFunctor.obj x))) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.map m')).hom.app (op U) z := by
  set i : (DerivedCategory.Q (C := E)).obj Krep ≅ P :=
    eqToIso (congrArg (DerivedCategory.Q (C := E)).obj hRep) ≪≫ DerivedCategory.Q.objObjPreimageIso P with hi
  have e₁ : (κ ≪≫ G.mapIso i ≪≫
      (DerivedCategory.Q.objObjPreimageIso (G.obj P)).symm).hom =
      (κ.hom ≫ G.map i.hom) ≫
        (DerivedCategory.Q.objObjPreimageIso (G.obj P)).inv :=
    (Category.assoc _ _ _).symm
  have e₂ : (κ.hom ≫ G.map i.hom) ≫
        G.map cmp.hom =
      κ.hom ≫ G.map
            (eqToIso (congrArg (DerivedCategory.Q (C := E)).obj hRep) ≪≫
              DerivedCategory.Q.objObjPreimageIso P ≪≫ cmp).hom := by
    rw [Category.assoc, ← Functor.map_comp, hi]
    simp only [Iso.trans_hom, Category.assoc]
  exact derivedPicardStackClass_comp_of_value_of_eq hAssign hAssign' K G
    (κ.hom ≫ G.map i.hom) m cmp.hom c' m' hsq hP hM α
    _ e₁ hα α' hα' U x z _ e₂.symm (fun γ hγ => hz γ hRep hγ)

end HodgeAtoms.Stack
