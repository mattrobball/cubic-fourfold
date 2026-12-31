module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F₀ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}

/-- The coherent action on the action-diagram 2-fibre product, with its restriction
taken to be its own restriction. -/
def coherentActionTwoFibreProductAction
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    CoherentGroupPresheafAction (yonedaGrp.obj G)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
        (coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g)) where
  action := coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g
  restrict := rfl

/-- An equivalence with the action-diagram 2-fibre product gives an equivalence with the
underlying pseudofunctor of its coherent action. -/
theorem exists_hom_coherentActionTwoFibreProductAction
    {W : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) W}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (hA : ∃ α : A.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g,
      ∀ x, (α.app x).toFunctor.IsEquivalence) :
    ∃ α : A.action ⟶ (coherentActionTwoFibreProductAction G f g).action,
      ∀ x, (α.app x).toFunctor.IsEquivalence :=
  hA

/-- The unitor identifying the double-opposite composite with the original action. -/
def coherentActionDoubleUnitor {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    (CategoryTheory.opOp
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        ((CategoryTheory.unopUnop
          (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
            A.action) ⟶ A.action where
  app _ := CategoryStruct.id _
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro a b f g hη
    obtain rfl := LocallyDiscrete.eq_of_hom hη
    obtain rfl := Subsingleton.elim hη (𝟙 _)
    simp only [PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id := by
    intro a
    ext y
    change 𝟙 _ ≫ (A.action.mapId a).hom.toNatTrans.app y =
      ((((CategoryTheory.opOp (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp ((CategoryTheory.unopUnop (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action)).mapId a).hom.toNatTrans.app y) ≫
        𝟙 _ ≫ 𝟙 _
    rw [← Pseudofunctor.mapId'_eq_mapId A.action,
      ← Pseudofunctor.mapId'_eq_mapId (((CategoryTheory.opOp (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp ((CategoryTheory.unopUnop (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action)))]
    simp only [Pseudofunctor.comp_mapId'_eq_mapId']
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  naturality_comp := by
    intro a b c f g
    ext y
    change 𝟙 _ ≫ (A.action.mapComp f g).hom.toNatTrans.app y =
      ((((CategoryTheory.opOp (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp ((CategoryTheory.unopUnop (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action)).mapComp f g).hom.toNatTrans.app y) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (A.action.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    rw [← Pseudofunctor.mapComp'_eq_mapComp A.action,
      ← Pseudofunctor.mapComp'_eq_mapComp (((CategoryTheory.opOp (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp ((CategoryTheory.unopUnop (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action)))]
    simp only [Pseudofunctor.comp_mapComp'_eq_mapComp']
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl

/-- The first projection from the action-diagram 2-fibre product. -/
def coherentActionTwoFibreProductFst
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    (coherentActionTwoFibreProductAction G f g).action ⟶ A₁.action :=
  (CategoryTheory.opOp
    (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((CategoryTheory.unopUnop
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
          f)
      ((CategoryTheory.unopUnop
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
          g)) ≫ coherentActionDoubleUnitor G A₁

/-- The second projection from the action-diagram 2-fibre product. -/
def coherentActionTwoFibreProductSnd
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    (coherentActionTwoFibreProductAction G f g).action ⟶ A₂.action :=
  (CategoryTheory.opOp
    (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      ((CategoryTheory.unopUnop
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
          f)
      ((CategoryTheory.unopUnop
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
          g)) ≫ coherentActionDoubleUnitor G A₂

/-- The two projections of the action-diagram 2-fibre product commute over the target, and
form a 2-pullback in the fibre over every label. -/
theorem exists_coherentActionTwoFibreProduct_square
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    ∃ ε : coherentActionTwoFibreProductFst G f g ≫ f ≅ coherentActionTwoFibreProductSnd G f g ≫ g,
      (∀ (b) {x y : (coherentActionTwoFibreProductAction G f g).action.obj b}
        (n : ((coherentActionTwoFibreProductFst G f g).app b).toFunctor.obj x ⟶
          ((coherentActionTwoFibreProductFst G f g).app b).toFunctor.obj y)
        (m : ((coherentActionTwoFibreProductSnd G f g).app b).toFunctor.obj x ⟶
          ((coherentActionTwoFibreProductSnd G f g).app b).toFunctor.obj y),
        (f.app b).toFunctor.map n ≫ (ε.hom.as.app b).toNatTrans.app y =
          (ε.hom.as.app b).toNatTrans.app x ≫ (g.app b).toFunctor.map m →
        ∃! h : x ⟶ y, ((coherentActionTwoFibreProductFst G f g).app b).toFunctor.map h = n ∧
          ((coherentActionTwoFibreProductSnd G f g).app b).toFunctor.map h = m) ∧
      ∀ (b) (y : A₁.action.obj b) (c : A₂.action.obj b)
        (ζ : (f.app b).toFunctor.obj y ≅ (g.app b).toFunctor.obj c),
        ∃ (z : (coherentActionTwoFibreProductAction G f g).action.obj b)
          (a : y ≅ ((coherentActionTwoFibreProductFst G f g).app b).toFunctor.obj z)
          (d : c ≅ ((coherentActionTwoFibreProductSnd G f g).app b).toFunctor.obj z),
          (f.app b).toFunctor.map a.hom ≫ (ε.hom.as.app b).toNatTrans.app z =
            ζ.hom ≫ (g.app b).toFunctor.map d.hom := by
  have hFst : ∀ {a b} (h : a ⟶ b) (x : (coherentActionTwoFibreProductAction G f g).action.obj a),
      (((coherentActionTwoFibreProductFst G f g).naturality h).hom.toNatTrans.app x :) =
        eqToHom (rfl : ((coherentActionTwoFibreProductFst G f g).app b).toFunctor.obj
          (((coherentActionTwoFibreProductAction G f g).action.map h).toFunctor.obj x) = _) := by
    intro a b h x
    unfold coherentActionTwoFibreProductFst
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ h x).trans (Category.comp_id _)
  have hSnd : ∀ {a b} (h : a ⟶ b) (x : (coherentActionTwoFibreProductAction G f g).action.obj a),
      (((coherentActionTwoFibreProductSnd G f g).naturality h).hom.toNatTrans.app x :) =
        eqToHom (rfl : ((coherentActionTwoFibreProductSnd G f g).app b).toFunctor.obj
          (((coherentActionTwoFibreProductAction G f g).action.map h).toFunctor.obj x) = _) := by
    intro a b h x
    unfold coherentActionTwoFibreProductSnd
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ h x).trans (Category.comp_id _)
  let ε : coherentActionTwoFibreProductFst G f g ≫ f ≅
      coherentActionTwoFibreProductSnd G f g ≫ g :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => (show Limits.CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor
          from x).iso)
        (fun {x y} φ => (show Limits.CategoricalPullback.Hom
          (show Limits.CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor from x)
          y from φ).w)))
      (fun {a b} h => by
        ext x
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        erw [hFst h x, hSnd h x]
        let x' : Limits.CategoricalPullback (f.app a).toFunctor (g.app a).toFunctor := x
        change ((f.naturality h).hom.toNatTrans.app x'.fst ≫
              (A₀.action.map h).toFunctor.map x'.iso.hom ≫
                (g.naturality h).inv.toNatTrans.app x'.snd) ≫
            (g.app b).toFunctor.map (𝟙 _) ≫ (g.naturality h).hom.toNatTrans.app x'.snd =
          ((f.app b).toFunctor.map (𝟙 _) ≫ (f.naturality h).hom.toNatTrans.app x'.fst) ≫
            (A₀.action.map h).toFunctor.map x'.iso.hom
        simp only [CategoryTheory.Functor.map_id, Category.assoc]
        erw [Category.id_comp, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
          Category.comp_id])
  refine ⟨ε, fun b x y n m hsq => ?_, fun b y c ζ => ?_⟩
  · let x' : Limits.CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor := x
    let y' : Limits.CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor := y
    let h₀ : x' ⟶ y' := { fst := n, snd := m, w := hsq }
    refine ⟨h₀, ⟨rfl, rfl⟩, fun h' hh => ?_⟩
    exact Limits.CategoricalPullback.hom_ext (f := (show x' ⟶ y' from h')) (g := h₀) hh.1 hh.2
  · refine ⟨(⟨y, c, ζ⟩ :
        Limits.CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor),
      Iso.refl _, Iso.refl _, ?_⟩
    change (f.app b).toFunctor.map (𝟙 y) ≫ ζ.hom = ζ.hom ≫ (g.app b).toFunctor.map (𝟙 c)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

end HodgeAtoms.Stack
