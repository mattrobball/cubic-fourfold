module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_value
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.derived
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.chart_class
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.representative_value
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
/-- A chosen representative already suffices to compute the class of
a point from the cycle formula, before any obstruction arrow. -/
theorem markedRepresentativeValue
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
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : DerivedCategory E ⥤ DerivedCategory (Sheaf J AddCommGrpCat.{w})) (Krep : CochainComplex E ℤ)
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    (κ : DerivedCategory.Q.obj K ≅ G.obj ((DerivedCategory.Q (C := E)).obj Krep))
    {P P' : DerivedCategory E}
    (hRep : Krep = (DerivedCategory.Q (C := E)).objPreimage P)
    (cmp : P ≅ P')
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (G.obj P)))).diagram)
    (α : picardStackOfComplex J K ⟶ Pic)
    (hα : HEq α (maps (κ ≪≫
      G.mapIso (eqToIso (congrArg (DerivedCategory.Q (C := E)).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso P) ≪≫
      (DerivedCategory.Q.objObjPreimageIso (G.obj P)).symm).hom).toStrongTrans) (U : C)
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
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
      (G.map cmp.hom)).hom.app (op U)
        (derivedPicardStackClass (G.obj P) hP U ((α.app ⟨op U⟩).toFunctor.obj x)) = z := by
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
  let ψ := κ.hom ≫ G.map i.hom
  refine (exists_truncationCokernel_desc K (ψ ≫ G.map cmp.hom)).elim fun γ hγ => ?_
  have ha : HEq α (maps (ψ ≫ (DerivedCategory.Q.objObjPreimageIso (G.obj P)).inv)).toStrongTrans :=
    e₁ ▸ hα
  exact (derivedPicardStackClass_eq_quotientObjectValue hAssign K ψ (G.map cmp.hom)
    hP α ha U x γ hγ.2).trans (hz γ hRep (by rw [← e₂]; exact hγ.2))

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack
variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] (G₁ : A ⥤ B) (G₂ : B ⥤ B') (G₃ : A ⥤ A') (G₄ : A' ⥤ B')
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₃.Additive] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]

/-- A map out of the two-term complex gives a map out of its cokernel
by taking the degree-one cycle class. -/
theorem markedClassDesc [HasZeroMorphisms B'] [HasCokernels B'] [G₂.PreservesZeroMorphisms]
    (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) {Z : DerivedCategory A}
    (d : Arrow B)
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z) :
    ∃ Θ : cokernel (G₂.map d.hom) ⟶
        G₄.obj ((DerivedCategory.homologyFunctor A' 1).obj (G₃.mapDerivedCategory.obj Z)),
      cokernel.π (G₂.map d.hom) ≫ Θ =
        G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
          homologySquare G₁ G₂ G₃ G₄ σ Z := by
  have hz : G₂.map d.hom ≫ G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d)
      (doubleInclusion d) (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
      homologySquare G₁ G₂ G₃ G₄ σ Z = 0 := by
    rw [← Category.assoc, ← G₂.map_comp, ← Category.assoc, comp_derivedCycleClass_doubleInclusion,
      zero_comp, G₂.map_zero, zero_comp]
  exact ⟨cokernel.desc _ _ hz, cokernel.π_desc _ _ hz⟩

end HodgeAtoms.Stack
