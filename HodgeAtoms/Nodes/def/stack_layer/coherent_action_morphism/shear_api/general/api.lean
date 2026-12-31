module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The public point-label natural transformation of a group object, labelling each point
`x : U ⟶ G.X` by itself. It is the public form of the private point-label transformation
of `coherentActionMorphism`. -/
def pointLabel {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : Grp C) :
    (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor ⟶
      (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor :=
  coherentActionPointLabel G

/-- The inverse point-label natural transformation on `(Over G.X)ᵒᵖ`, labelling each point
`x : U ⟶ G.X` by its group inverse `x ≫ ι[G.X]`. -/
def coherentActionPointLabelInv {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : Grp C) :
    (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor ⟶
      (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor := by
  let P := yonedaGrp.obj G
  let I := (Over.forget G.X).op ⋙ P.singleObjSection.toFunctor
  let tInv (x : (Over G.X)ᵒᵖ) : P.obj (op x.unop.left) := x.unop.hom ≫ ι[G.X]
  let label (x : (Over G.X)ᵒᵖ) : I.obj x ⟶ I.obj x := ⟨𝟙 (op x.unop.left), tInv x⟩
  refine { app := label, naturality := ?_ }
  intro x y f
  have h : P.singleObjFiber (I.map f ≫ label y) =
      P.singleObjFiber (label x ≫ I.map f) := by
    rw [Functor.singleObjFiber_comp, Functor.singleObjFiber_comp]
    have hi : P.singleObjFiber (I.map f) = 1 :=
      (P.singleObjFiber_def (I.map f)).trans (P.singleObjSection_map f.unop.left.op)
    rw [hi, map_one, mul_one, one_mul, Functor.singleObjFiber_def, Functor.singleObjFiber_def]
    change y.unop.hom ≫ ι[G.X] = f.unop.left ≫ (x.unop.hom ≫ ι[G.X])
    rw [← Category.assoc, Over.w f.unop]
  refine Grothendieck.ext _ _ ?_ ?_
  · exact (Category.comp_id f.unop.left.op).trans (Category.id_comp f.unop.left.op).symm
  · rw [Functor.singleObjFiber_def, Functor.singleObjFiber_def] at h
    exact (Category.id_comp (I.map f ≫ label y).fiber).trans h

/-- `coherentActionPointLabel G` and `coherentActionPointLabelInv G` are inverse natural
automorphisms of `(Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor`. -/
theorem pointLabel_comp_inv {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : Grp C) :
    pointLabel G ≫ coherentActionPointLabelInv G = 𝟙 _ := by
  change coherentActionPointLabel G ≫ coherentActionPointLabelInv G = 𝟙 _
  ext x
  let P := yonedaGrp.obj G
  refine Grothendieck.ext _ _ (Category.id_comp _) ?_
  have h : P.singleObjFiber ((coherentActionPointLabel G).app x ≫
      (coherentActionPointLabelInv G).app x) = 1 := by
    rw [Functor.singleObjFiber_comp,
      show ((coherentActionPointLabelInv G).app x).base = 𝟙 _ from rfl, P.map_id,
      GrpCat.id_apply, Functor.singleObjFiber_def, Functor.singleObjFiber_def]
    dsimp only [coherentActionPointLabelInv, coherentActionPointLabel]
    have hinv : (x.unop.hom ≫ ι[G.X] : P.obj (op x.unop.left)) = (x.unop.hom : P.obj (op x.unop.left))⁻¹ := rfl
    rw [hinv, inv_mul_cancel]
  rw [Functor.singleObjFiber_def] at h
  exact (Category.id_comp _).trans h

theorem coherentActionPointLabelInv_comp {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : Grp C) :
    coherentActionPointLabelInv G ≫ pointLabel G = 𝟙 _ := by
  change coherentActionPointLabelInv G ≫ coherentActionPointLabel G = 𝟙 _
  ext x
  let P := yonedaGrp.obj G
  refine Grothendieck.ext _ _ (Category.id_comp _) ?_
  have h : P.singleObjFiber ((coherentActionPointLabelInv G).app x ≫
      (coherentActionPointLabel G).app x) = 1 := by
    rw [Functor.singleObjFiber_comp,
      show ((coherentActionPointLabel G).app x).base = 𝟙 _ from rfl, P.map_id,
      GrpCat.id_apply, Functor.singleObjFiber_def, Functor.singleObjFiber_def]
    dsimp only [coherentActionPointLabelInv, coherentActionPointLabel]
    have hinv : (x.unop.hom ≫ ι[G.X] : P.obj (op x.unop.left)) = (x.unop.hom : P.obj (op x.unop.left))⁻¹ := rfl
    rw [hinv, mul_inv_cancel]
  rw [Functor.singleObjFiber_def] at h
  exact (Category.id_comp _).trans h

/-- Helper: given inverse natural transformations `σ, τ : I ⟶ I`, the induced strong
transformations `B.mapNatTrans σ` and `B.mapNatTrans τ` yield quasi-inverse endofunctors
of `(I.toPseudofunctor.comp B).CoGrothendieck`. -/
theorem mapCompIso_hom_base {C : Type*} [Category C]
    {F G H' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    (α : F ⟶ G) (β : G ⟶ H') (x : F.CoGrothendieck) :
    ((Pseudofunctor.CoGrothendieck.mapCompIso α β).hom.app x).base = 𝟙 x.base := rfl

theorem mapCompIso_inv_base {C : Type*} [Category C]
    {F G H' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    (α : F ⟶ G) (β : G ⟶ H') (x : F.CoGrothendieck) :
    ((Pseudofunctor.CoGrothendieck.mapCompIso α β).inv.app x).base = 𝟙 x.base := rfl

theorem mapIdIso_hom_base {C : Type*} [Category C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) (x : F.CoGrothendieck) :
    ((Pseudofunctor.CoGrothendieck.mapIdIso F).hom.app x).base = 𝟙 x.base := rfl

theorem mapIdIso_inv_base {C : Type*} [Category C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) (x : F.CoGrothendieck) :
    ((Pseudofunctor.CoGrothendieck.mapIdIso F).inv.app x).base = 𝟙 x.base := rfl

theorem coGrothMapIso_hom_base {C : Type*} [Category C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a b : F ⟶ G} (i : a ≅ b) (x : F.CoGrothendieck) :
    ((coGrothendieckMapIso i).hom.app x).base = 𝟙 x.base := by
  rw [coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base]

theorem coGrothMapIso_inv_base {C : Type*} [Category C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a b : F ⟶ G} (i : a ≅ b) (x : F.CoGrothendieck) :
    ((coGrothendieckMapIso i).inv.app x).base = 𝟙 x.base := by
  have hc := congrArg Pseudofunctor.CoGrothendieck.Hom.base
    (CategoryTheory.Iso.hom_inv_id_app (coGrothendieckMapIso i) x)
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_base] at hc
  rw [coGrothMapIso_hom_base i x] at hc
  change 𝟙 x.base ≫ ((coGrothendieckMapIso i).inv.app x).base = 𝟙 x.base at hc
  rw [Category.id_comp] at hc
  exact hc

structure MapNatTransEquivData
    {C : Type*} [Category C] {D : Type*} [Category D]
    (I : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})
    (σ τ : I ⟶ I) where
  e1 : (Pseudofunctor.CoGrothendieck.map (B.mapNatTrans σ) ⋙
      Pseudofunctor.CoGrothendieck.map (B.mapNatTrans τ)) ≅
        𝟭 (I.toPseudofunctor.comp B).CoGrothendieck
  e2 : (Pseudofunctor.CoGrothendieck.map (B.mapNatTrans τ) ⋙
      Pseudofunctor.CoGrothendieck.map (B.mapNatTrans σ)) ≅
        𝟭 (I.toPseudofunctor.comp B).CoGrothendieck
  e1_hom_base : ∀ x, (e1.hom.app x).base = 𝟙 x.base
  e1_inv_base : ∀ x, (e1.inv.app x).base = 𝟙 x.base
  e2_hom_base : ∀ x, (e2.hom.app x).base = 𝟙 x.base
  e2_inv_base : ∀ x, (e2.inv.app x).base = 𝟙 x.base

def mapNatTrans_coGrothendieck_equiv
    {C : Type*} [Category C] {D : Type*} [Category D]
    (I : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})
    (σ τ : I ⟶ I) (hστ : σ ≫ τ = 𝟙 I) (hτσ : τ ≫ σ = 𝟙 I) :
    MapNatTransEquivData I B σ τ := by
  let e1 : (Pseudofunctor.CoGrothendieck.map (B.mapNatTrans σ) ⋙
      Pseudofunctor.CoGrothendieck.map (B.mapNatTrans τ)) ≅
        𝟭 (I.toPseudofunctor.comp B).CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.mapCompIso (B.mapNatTrans σ) (B.mapNatTrans τ)).symm ≪≫
      coGrothendieckMapIso
        ((B.mapNatTransComp σ τ).symm ≪≫
          eqToIso (by rw [hστ]) ≪≫
          B.mapNatTransId I) ≪≫
      Pseudofunctor.CoGrothendieck.mapIdIso (I.toPseudofunctor.comp B)
  let e2 : (Pseudofunctor.CoGrothendieck.map (B.mapNatTrans τ) ⋙
      Pseudofunctor.CoGrothendieck.map (B.mapNatTrans σ)) ≅
        𝟭 (I.toPseudofunctor.comp B).CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.mapCompIso (B.mapNatTrans τ) (B.mapNatTrans σ)).symm ≪≫
      coGrothendieckMapIso
        ((B.mapNatTransComp τ σ).symm ≪≫
          eqToIso (by rw [hτσ]) ≪≫
          B.mapNatTransId I) ≪≫
      Pseudofunctor.CoGrothendieck.mapIdIso (I.toPseudofunctor.comp B)
  refine
    { e1 := e1
      e2 := e2
      e1_hom_base := ?_
      e1_inv_base := ?_
      e2_hom_base := ?_
      e2_inv_base := ?_ }
  · intro x
    dsimp only [e1]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have h1 := mapCompIso_inv_base (B.mapNatTrans σ) (B.mapNatTrans τ) x
    have h2 := coGrothMapIso_hom_base
      ((B.mapNatTransComp σ τ).symm ≪≫ eqToIso (by rw [hστ]) ≪≫
        B.mapNatTransId I) x
    have h3 := mapIdIso_hom_base (I.toPseudofunctor.comp B) x
    rw [h1, h2, h3]
    have hid : (𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base : x.base ⟶ x.base) = 𝟙 x.base := by simp
    exact hid
  · intro x
    dsimp only [e1]
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have h1 := mapIdIso_inv_base (I.toPseudofunctor.comp B) x
    have h2 := coGrothMapIso_inv_base
      ((B.mapNatTransComp σ τ).symm ≪≫ eqToIso (by rw [hστ]) ≪≫
        B.mapNatTransId I) x
    have h3 := mapCompIso_hom_base (B.mapNatTrans σ) (B.mapNatTrans τ) x
    rw [h1, h2, h3]
    have hid : ((𝟙 x.base ≫ 𝟙 x.base) ≫ 𝟙 x.base : x.base ⟶ x.base) = 𝟙 x.base := by simp
    exact hid
  · intro x
    dsimp only [e2]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have h1 := mapCompIso_inv_base (B.mapNatTrans τ) (B.mapNatTrans σ) x
    have h2 := coGrothMapIso_hom_base
      ((B.mapNatTransComp τ σ).symm ≪≫ eqToIso (by rw [hτσ]) ≪≫
        B.mapNatTransId I) x
    have h3 := mapIdIso_hom_base (I.toPseudofunctor.comp B) x
    rw [h1, h2, h3]
    have hid : (𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base : x.base ⟶ x.base) = 𝟙 x.base := by simp
    exact hid
  · intro x
    dsimp only [e2]
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have h1 := mapIdIso_inv_base (I.toPseudofunctor.comp B) x
    have h2 := coGrothMapIso_inv_base
      ((B.mapNatTransComp τ σ).symm ≪≫ eqToIso (by rw [hτσ]) ≪≫
        B.mapNatTransId I) x
    have h3 := mapCompIso_hom_base (B.mapNatTrans τ) (B.mapNatTrans σ) x
    rw [h1, h2, h3]
    have hid : ((𝟙 x.base ≫ 𝟙 x.base) ≫ 𝟙 x.base : x.base ⟶ x.base) = 𝟙 x.base := by simp
    exact hid

/-- The quasi-inverse CoGrothendieck data for the point-label and inverse point-label
natural transformations of a group object. -/
def mapNatTrans_coGrothendieck_equiv_pointLabel
    {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} :
    MapNatTransEquivData
      ((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor) B
      (pointLabel G) (coherentActionPointLabelInv G) :=
  mapNatTrans_coGrothendieck_equiv _ B _ _
    (pointLabel_comp_inv G) (coherentActionPointLabelInv_comp G)

/-- Object part of forgetting the slice base of the CoGrothendieck construction along a
functor `W : C' ⥤ C`. -/
abbrev coGrothendieckDropObj
    {C C' D : Type*} [Category C] [Category C'] [Category D]
    (W : C' ⥤ C) (F : Cᵒᵖ ⥤ D)
    (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})
    (a : ((W.op ⋙ F).toPseudofunctor.comp B).CoGrothendieck) :
    (F.toPseudofunctor.comp B).CoGrothendieck :=
  ⟨W.obj a.base, a.fiber⟩

/-- Morphism part of forgetting the slice base of the CoGrothendieck construction along a
functor `W : C' ⥤ C`. -/
abbrev coGrothendieckDropMap
    {C C' D : Type*} [Category C] [Category C'] [Category D]
    (W : C' ⥤ C) (F : Cᵒᵖ ⥤ D)
    (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})
    {a c : ((W.op ⋙ F).toPseudofunctor.comp B).CoGrothendieck}
    (f : a ⟶ c) :
    coGrothendieckDropObj W F B a ⟶ coGrothendieckDropObj W F B c :=
  ⟨W.map f.base, f.fiber⟩

end HodgeAtoms.Stack
