module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.diagram_value
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.closed_class_local
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Classes of points computed on any representing complex

The sections of the first homology of an object of the derived category which are classes of points of
its derived Picard stack are the values of the points of the quotient stack of the truncated arrow of
any complex which represents the object.
-/

public section

set_option autoImplicit false

universe u v w t ux vx ud vd

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For a derived Picard assignment and two objects `K` and `K'` which represent `P`, a section which
is the value of a point of the quotient stack of `K` is the value of a point of that of `K'`. -/
theorem exists_diagramValue_of_representatives {X : Type ux} {D : Type ud} [Category.{vx} X]
    [Category.{vd} D] {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {L : X ⥤ D}
    {Dg : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (Dg K).Transition}
    {maps : PicardStackDiagram.LocalizedMaps Dg h L.obj}
    {chain : ∀ {K K'}, (K ⟶ K') → (Dg K).Hom (Dg K') (h K) (h K')}
    (hAssign : IsDerivedPicardAssignment J trunc L Dg h (@maps) (@chain))
    (H : D ⥤ Sheaf J AddCommGrpCat.{w})
    (γ : ∀ K, cokernel (trunc.obj K).hom ⟶ H.obj (L.obj K))
    (hγ : ∀ {K K' : X} (f : K ⟶ K'),
      cokernel.map (trunc.obj K).hom (trunc.obj K').hom (trunc.map f).left (trunc.map f).right
        (trunc.map f).w ≫ γ K' = γ K ≫ H.map (L.map f))
    (hL : ∀ {K K' : X} (φ : L.obj K ⟶ L.obj K'),
      ∃ (M : X) (g : K ⟶ M) (s : K' ⟶ M), IsIso (L.map s) ∧ φ ≫ L.map s = L.map g)
    {K K' : X} {P : D} (e : L.obj K ≅ P) (e' : L.obj K' ≅ P)
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J (trunc.obj K)).diagram)
    (hP' : Pic' = (PicardStackDiagram.ofArrow J (trunc.obj K')).diagram) {U : C}
    (s : (H.obj P).obj.obj (op U))
    (hs : ∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U,
      diagramValue hP (γ K ≫ H.map e.hom) z.base z.fiber = (H.obj P).obj.map ρ.hom.op s) :
    ∃ z : Pic'.CoGrothendieck, ∃ ρ : z.base ≅ U,
      diagramValue hP' (γ K' ≫ H.map e'.hom) z.base z.fiber = (H.obj P).obj.map ρ.hom.op s := by
  obtain ⟨z, ρ, hz⟩ := hs
  obtain ⟨α, hα⟩ := heq_strongTrans_of_eq
    (hP.trans (congrArg (fun q => q.1.diagram) (hAssign.1 K)).symm)
    (hP'.trans (congrArg (fun q => q.1.diagram) (hAssign.1 K')).symm)
    (maps (e.hom ≫ 𝟙 P ≫ e'.inv)).toStrongTrans
  refine ⟨⟨z.base, (α.app ⟨op z.base⟩).toFunctor.obj z.fiber⟩, ρ, ?_⟩
  refine (diagramValue_map hAssign H γ hγ hL e e' (𝟙 P) hP hP' α hα z.base z.fiber).trans ?_
  rw [H.map_id]
  exact hz

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]

/-- For the assignment of maps to morphisms of the derived category, a section which is the value of a
point of the quotient stack of one complex representing `P` is the value of a point of that of any
other. -/
theorem exists_derivedDiagramValue_of_representatives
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
    {K K' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _}
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (e : DerivedCategory.Q.obj K ≅ P)
    (e' : DerivedCategory.Q.obj K' ≅ P) {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K)).diagram)
    (hP' : Pic' = (PicardStackDiagram.ofArrow J ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K')).diagram)
    {U : C}
    (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U))
    (hs : ∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U, (by
      with_reducible
        exact diagramValue hP
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map e.hom)
          z.base z.fiber) =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map
          ρ.hom.op s) :
    ∃ z : Pic'.CoGrothendieck, ∃ ρ : z.base ≅ U, (by
      with_reducible
        exact diagramValue hP'
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K').hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map e'.hom)
          z.base z.fiber) =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map
          ρ.hom.op s := by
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
  with_reducible
    exact exists_diagramValue_of_representatives hAssign
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1)
      (fun K => (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom)
      (fun f => truncationCokernelIso_naturality (A := Sheaf J AddCommGrpCat.{w}) f) hL
      e e' hP hP' s hs

omit [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})] in
/-- For the quotient stack of an arrow itself the values are those of quotient objects. -/
theorem exists_diagramValue_rfl_iff {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    {F : Sheaf J AddCommGrpCat.{w}} (γ : cokernel a.hom ⟶ F) {U : C} (s : F.obj.obj (op U)) :
    (∃ z : (PicardStackDiagram.ofArrow J a).diagram.CoGrothendieck, ∃ ρ : z.base ≅ U,
      diagramValue (a := a) rfl γ z.base z.fiber = F.obj.map ρ.hom.op s) ↔
    ∃ y : (abelianQuotientStack J a.left a.right a.hom).CoGrothendieck, ∃ ρ : y.base ≅ U,
      quotientObjectValue γ y.base y.fiber = F.obj.map ρ.hom.op s :=
  ⟨fun ⟨z, ρ, h⟩ => ⟨z, ρ, (diagramValue_rfl γ z.base z.fiber).symm.trans h⟩,
    fun ⟨z, ρ, h⟩ => ⟨z, ρ, (diagramValue_rfl γ z.base z.fiber).trans h⟩⟩

/-- The class of a point of the derived Picard stack is its value under the identification of the
cokernel of the truncated arrow of the chosen representing complex with the homology. -/
theorem picardPointClass_eq_diagramValue (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf P Pic)
    (z : Pic.CoGrothendieck) :
    picardPointClass P h z = (by
      with_reducible
        exact diagramValue ((isPicardStackOf_iff P Pic).1 h)
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w})
              (DerivedCategory.Q.objPreimage P)).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
              (DerivedCategory.Q.objObjPreimageIso P).hom) z.base z.fiber) := by
  refine (picardPointClass_eq P h z).trans ((derivedPicardStackClass_eq P
    ((isPicardStackOf_iff P Pic).1 h) z.base z.fiber).trans ?_)
  with_reducible
    exact congrArg (fun γ => diagramValue ((isPicardStackOf_iff P Pic).1 h) γ z.base z.fiber)
      (truncationCokernelMap_eq (A := Sheaf J AddCommGrpCat.{w}) (DerivedCategory.Q.objPreimage P)
        (DerivedCategory.Q.objObjPreimageIso P))

variable (J) in
/-- There is a derived Picard assignment for the good truncation of complexes of abelian sheaves. -/
theorem exists_derivedPicardAssignment :
    ∃ (Dg : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Cᵒᵖ)
      (h : ∀ K, (Dg K).Transition)
      (maps : PicardStackDiagram.LocalizedMaps Dg h
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (chain : ∀ {K L}, (K ⟶ L) → (Dg K).Hom (Dg L) (h K) (h L)),
      IsDerivedPicardAssignment J
        (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
        DerivedCategory.Q Dg h (@maps) (@chain) := by
  have hex := derivedPicard_assignment J
  dsimp only at hex
  obtain ⟨maps, hex⟩ := hex
  obtain ⟨chain, hA⟩ := hex
  exact ⟨_, _, maps, chain, hA⟩

/-- Let `K` be a complex which represents `P`. A section of the first homology of `P` is the class of a
point of the derived Picard stack of `P` if and only if it is the value of a point of the quotient
stack of the truncated arrow of `K`. -/
theorem exists_picardPointClass_iff_diagramValue
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ≅ P)
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (hPic : IsPicardStackOf P Pic)
    (hK : Pic' = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K)).diagram)
    {U : C}
    (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U)) :
    (∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U, picardPointClass P hPic z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map ρ.hom.op s) ↔
    ∃ z : Pic'.CoGrothendieck, ∃ ρ : z.base ≅ U, (by
      with_reducible
        exact diagramValue hK
          ((truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ.hom)
          z.base z.fiber) =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map
          ρ.hom.op s := by
  refine Iff.trans (exists_congr fun z => exists_congr fun ρ =>
    iff_of_eq (congrArg (· = _) (picardPointClass_eq_diagramValue P hPic z))) ?_
  refine (exists_derivedPicardAssignment J).elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ hA => ?_
  with_reducible
    exact Iff.intro
      (exists_derivedDiagramValue_of_representatives hA (DerivedCategory.Q.objObjPreimageIso P) ψ
        ((isPicardStackOf_iff P Pic).1 hPic) hK s)
      (exists_derivedDiagramValue_of_representatives hA ψ (DerivedCategory.Q.objObjPreimageIso P)
        hK ((isPicardStackOf_iff P Pic).1 hPic) s)

/-- The same comparison, with the values of points of the quotient stack of the truncated arrow. -/
theorem exists_picardPointClass_iff_quotientObjectValue
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : DerivedCategory.Q.obj K ≅ P)
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (hPic : IsPicardStackOf P Pic)
    {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    (ha : (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K = a)
    (γ : cokernel a.hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P)
    (hγ : ∀ γ' : cokernel ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K).hom ⟶
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P, HEq γ' γ →
      γ' = (by
        with_reducible
          exact (truncationCokernelIso (A := Sheaf J AddCommGrpCat.{w}) K).hom ≫
            (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ.hom))
    {U : C}
    (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U)) :
    (∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U, picardPointClass P hPic z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map ρ.hom.op s) ↔
    ∃ y : (abelianQuotientStack J a.left a.right a.hom).CoGrothendieck, ∃ ρ : y.base ≅ U,
      quotientObjectValue γ y.base y.fiber =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map
          ρ.hom.op s := by
  subst ha
  rw [hγ γ HEq.rfl]
  exact (exists_picardPointClass_iff_diagramValue K ψ hPic rfl s).trans
    (exists_diagramValue_rfl_iff _ s)

end HodgeAtoms.Stack
