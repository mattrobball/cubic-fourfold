module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# Forgetting the label for a trivial action

A pseudofunctor on the delooping that is pulled back from the base describes a trivial action. Its
labelled total category maps to the total category of the pseudofunctor on the base. An arrow of the
labelled total category is determined by its label and its image under this functor.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v w v₁ v₂ v₃ u₁ u₂ u₃ r

set_option backward.isDefEq.respectTransparency false

section Forget

variable {D : Type u₂} [Category.{v₂} D] {D' : Type u₃} [Category.{v₃} D'] (J : D ⥤ D')
  (K : LocallyDiscrete D' ⥤ᵖ Cat.{v, w})

/-- The unit comparison of a restriction, along any arrow equal to the identity. -/
private theorem comp_mapId'_inv_app {x : LocallyDiscrete D} {r : x ⟶ x} (h : r = 𝟙 x)
    (h' : J.toPseudofunctor.map r = 𝟙 _) (X : (J.toPseudofunctor.comp K).obj x) :
    ((J.toPseudofunctor.comp K).mapId' r h).inv.toNatTrans.app X =
      (K.mapId' (J.toPseudofunctor.map r) h').inv.toNatTrans.app X := by
  subst h
  rw [mapId'_eq_mapId]
  exact comp_mapId_inv_app K J x X

/-- The composition comparison of a restriction, along any arrow equal to the composite. -/
private theorem comp_mapComp'_inv_app {x y z : LocallyDiscrete D} (p : x ⟶ y) (q : y ⟶ z)
    {r : x ⟶ z} (h : p ≫ q = r)
    (h' : J.toPseudofunctor.map p ≫ J.toPseudofunctor.map q = J.toPseudofunctor.map r)
    (X : (J.toPseudofunctor.comp K).obj x) :
    ((J.toPseudofunctor.comp K).mapComp' p q r h).inv.toNatTrans.app X =
      (K.mapComp' (J.toPseudofunctor.map p) (J.toPseudofunctor.map q) (J.toPseudofunctor.map r)
        h').inv.toNatTrans.app X := by
  subst h
  rw [mapComp'_eq_mapComp]
  exact comp_mapComp_inv_app K J p q X

private theorem toPseudofunctor_map_comp {x y z : LocallyDiscrete D} (p : x ⟶ y) (q : y ⟶ z)
    {r : x ⟶ z} (h : p ≫ q = r) :
    J.toPseudofunctor.map p ≫ J.toPseudofunctor.map q = J.toPseudofunctor.map r := by
  subst h
  exact (LocallyDiscrete.eq_of_hom (J.toPseudofunctor.mapComp p q).hom).symm

private theorem toPseudofunctor_map_id {x : LocallyDiscrete D} {r : x ⟶ x} (h : r = 𝟙 x) :
    J.toPseudofunctor.map r = 𝟙 _ := by
  subst h
  exact LocallyDiscrete.eq_of_hom (J.toPseudofunctor.mapId x).hom

/-- The functor from the total category of all arrows of `D`, for a pseudofunctor pulled back from
`D'`, to the total category of all arrows of `D'`. -/
def labelledTotalForget : LabelledTotal (J.toPseudofunctor.comp K) ⥤ LabelledTotal K where
  obj x := ⟨op (J.obj x.base.unop), x.fiber⟩
  map f := ⟨(J.map f.base.unop).op, f.fiber⟩
  map_id x := by
    refine CoGrothendieck.Hom.ext _ _ (congrArg Quiver.Hom.op (J.map_id x.base.unop)) ?_
    have h₁ := comp_mapId_inv_app (J.toPseudofunctor.comp K) (unopUnop D) ⟨op x.base⟩ x.fiber
    have h₂ := comp_mapId_inv_app K (unopUnop D') ⟨op (op (J.obj x.base.unop))⟩ x.fiber
    have e₁ := LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapId ⟨op x.base⟩).hom
    refine (h₁.trans (comp_mapId'_inv_app J K e₁ (toPseudofunctor_map_id J e₁) x.fiber)).trans ?_
    exact (mapId'_inv_app_congr K _ (LocallyDiscrete.eq_of_hom
      ((unopUnop D').toPseudofunctor.mapId ⟨op (op (J.obj x.base.unop))⟩).hom) x.fiber).trans
        (congrArg (fun t => t ≫ eqToHom _) h₂.symm)
  map_comp {x y z} f g := by
    refine CoGrothendieck.Hom.ext _ _
      (congrArg Quiver.Hom.op (J.map_comp g.base.unop f.base.unop)) ?_
    have e₁ := (LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapComp g.base.op.toLoc
      f.base.op.toLoc).hom).symm
    have h₁ := (comp_mapComp_inv_app (J.toPseudofunctor.comp K) (unopUnop D) g.base.op.toLoc
      f.base.op.toLoc z.fiber).trans (comp_mapComp'_inv_app J K _ _ e₁
        (toPseudofunctor_map_comp J _ _ e₁) z.fiber)
    have h₂ := comp_mapComp_inv_app K (unopUnop D') (J.map g.base.unop).op.op.toLoc
      (J.map f.base.unop).op.op.toLoc z.fiber
    have h₃ := h₁.trans (mapComp'_inv_app_congr K _ _ _
      (LocallyDiscrete.eq_of_hom ((unopUnop D').toPseudofunctor.mapComp
        (J.map g.base.unop).op.op.toLoc (J.map f.base.unop).op.op.toLoc).hom).symm z.fiber)
    have h₄ := h₃.trans (congrArg (fun t => t ≫ eqToHom _) h₂.symm)
    refine (congrArg (fun t => f.fiber ≫
      (K.map (J.map f.base.unop).toLoc).toFunctor.map g.fiber ≫ t) h₄).trans ?_
    exact ((Category.assoc _ _ _).trans
      (congrArg (fun t => f.fiber ≫ t) (Category.assoc _ _ _))).symm

end Forget

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

/-- Arrows of the delooping are determined by the arrow of the base and the label. -/
private theorem grothendieck_hom_eq
    {X Y : Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)} (a b : X ⟶ Y)
    (h : a.base = b.base) (h' : P.singleObjFiber a = P.singleObjFiber b) : a = b := by
  obtain ⟨a₀, a₁⟩ := a
  obtain ⟨b₀, b₁⟩ := b
  obtain rfl : a₀ = b₀ := h
  refine Grothendieck.ext _ _ rfl ((Category.id_comp _).trans ?_)
  exact (P.singleObjFiber_def _).symm.trans (h'.trans (P.singleObjFiber_def _))

variable {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- An arrow of the labelled total category of a trivial action is determined by its label and its
image in the total category without labels. -/
theorem labelled_hom_ext
    {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)).CoGrothendieck}
    (φ ψ : (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj y)
    (h : labelledArrowLabel φ = labelledArrowLabel ψ)
    (h' : (labelledTotalForget _ K).map φ = (labelledTotalForget _ K).map ψ) : φ = ψ := by
  obtain ⟨hb, hf⟩ := (CoGrothendieck.Hom.ext_iff _ _).mp h'
  have hb' : φ.base = ψ.base :=
    Quiver.Hom.unop_inj (grothendieck_hom_eq _ _ (Quiver.Hom.op_inj hb) h)
  exact CoGrothendieck.Hom.ext _ _ hb' hf

/-- The arrow with label `g` from `x` to itself given by a trivial action: without the label it is
the identity. -/
private theorem forget_labelArrow {U : C} (g : P.obj (op U)) (x : K.obj ⟨op U⟩) :
    (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map
      ((labelledTotalInclusion _ P.singleObjSection.toFunctor).map
          ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp
            ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
              K)) U).map (((P.singleObjSection.toFunctor.toPseudofunctor.comp
            ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
              K)).mapId ⟨op U⟩).inv.toNatTrans.app x)) ≫
        labelArrow ((Grothendieck.forget
          (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) g x) = 𝟙 _ := by
  let π := Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
  let u := ((P.singleObjSection.toFunctor.toPseudofunctor.comp
    (π.toPseudofunctor.comp K)).mapId ⟨op U⟩).inv.toNatTrans.app x
  have h₁ := labelledTotalInclusion_map_ι (P := P) (π.toPseudofunctor.comp K) (U := U) u
  let q := op (P.singleObjSection.toFunctor.obj (op U))
  let L := (unopUnop (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
    (π.toPseudofunctor.comp K)
  have h₂ := ι_map_comp_mk (F := L) (U := q) u (y := ⟨q, x⟩) (singleObjSectionLabel (op U) g).op
    (𝟙 _)
  have h₃ := (congrArg (fun k => k ≫ labelArrow (π.toPseudofunctor.comp K) g x) h₁).trans h₂
  refine (congrArg (labelledTotalForget π K).map h₃).trans ?_
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  refine (Category.comp_id u).trans ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  have e₁ := LocallyDiscrete.eq_of_hom
    (P.singleObjSection.toFunctor.toPseudofunctor.mapId ⟨op U⟩).hom
  have h₄ := (comp_mapId_inv_app (π.toPseudofunctor.comp K) P.singleObjSection.toFunctor ⟨op U⟩
    x).trans (comp_mapId'_inv_app π K e₁ (toPseudofunctor_map_id π e₁) x)
  have h₅ := comp_mapId_inv_app K (unopUnop Cᵒᵖ) ⟨op (op (op U))⟩ x
  exact h₄.trans h₅.symm

/-- A unit comparison followed by the arrow with label `g`: without the label it is the
identity. -/
theorem forget_unit_labelArrow {U : C} (g : P.obj (op U))
    (x : ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      K).obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {W₀ : (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)).CoGrothendieck}
    (h₀ : W₀ = ⟨U, (((Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K).map
        (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj x⟩)
    (κ : (⟨U, x⟩ : (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)).CoGrothendieck) ⟶ W₀)
    (hκ : HEq κ ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)) U).map (((P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)).mapId ⟨op U⟩).inv.toNatTrans.app x))) :
    (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map
      ((labelledTotalInclusion _ P.singleObjSection.toFunctor).map κ ≫
        (labelledTotalInclusion _ P.singleObjSection.toFunctor).map (eqToHom h₀) ≫
          labelArrow _ g x) = 𝟙 _ := by
  subst h₀
  obtain rfl := eq_of_heq hκ
  refine Eq.trans ?_ (forget_labelArrow g x)
  refine congrArg (labelledTotalForget _ K).map (congrArg (fun k => _ ≫ k) ?_)
  exact (congrArg (fun k => k ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

end HodgeAtoms.Stack
