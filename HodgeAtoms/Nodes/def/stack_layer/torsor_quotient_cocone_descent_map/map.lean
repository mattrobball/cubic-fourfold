module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.descent2
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Stack.TorsorCoconeDescent

universe u v₁ v₂

set_option backward.isDefEq.respectTransparency false

/-- Explicit descent of a restricted equivariant cocone from the torsor presentation of `[X/H]`
to the target fppf stack `Z`, constructed via Mathlib's `Pseudofunctor.DescentData` and
`Pseudofunctor.isEquivalence_toDescentData`. -/
def torsorQuotientCoconeDescentMap {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val where
  app U := (coconeAppF ρ X Z A c U).toCatHom
  naturality {U V} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => asIso (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)))
    (fun {x y} φ => by
      let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
      change (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.map f).toFunctor.map φ)) ≫
          (Z.val.mapId V).hom.toNatTrans.app _) ≫
          coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y) =
        coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x) ≫
          (Z.val.map f).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ) ≫
            (Z.val.mapId U).hom.toNatTrans.app _)
      have hsq : coconeMVert ρ X A ((P.map f).toFunctor.map φ) ≫ coconeMCart ρ X A f y =
          coconeMCart ρ X A f x ≫ coconeMVert ρ X A φ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [coconeMVert, coconeMCart]) ?_
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
        dsimp only [coconeMVert_def, coconeMCart_def]
        have hmcR : (P.mapComp f (𝟙 V)).inv.toNatTrans.app y =
            (P.mapId V).hom.toNatTrans.app ((P.map f).toFunctor.obj y) ≫ eqToHom (by simp) := by
          have := P.mapComp_id_right_inv_app f y
          simpa [coconeMapTwo_app_eq_eqToHom] using this
        have hmcL : (P.mapComp (𝟙 U) f).inv.toNatTrans.app y =
            (P.map f).toFunctor.map ((P.mapId U).hom.toNatTrans.app y) ≫ eqToHom (by simp) := by
          have := P.mapComp_id_left_inv_app f y
          simpa [coconeMapTwo_app_eq_eqToHom] using this
        have hinvU : (P.mapId U).inv.toNatTrans.app y ≫ (P.mapId U).hom.toNatTrans.app y = 𝟙 y :=
          Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId U) y
        change ((P.map f).toFunctor.map φ ≫ (P.mapId V).inv.toNatTrans.app ((P.map f).toFunctor.obj y)) ≫
            (P.map (𝟙 V)).toFunctor.map (𝟙 ((P.map f).toFunctor.obj y)) ≫
            (P.mapComp f (𝟙 V)).inv.toNatTrans.app y =
          (𝟙 ((P.map f).toFunctor.obj x) ≫
            (P.map f).toFunctor.map (φ ≫ (P.mapId U).inv.toNatTrans.app y) ≫
            (P.mapComp (𝟙 U) f).inv.toNatTrans.app y) ≫ eqToHom (by simp)
        rw [CategoryTheory.Functor.map_id, hmcR, hmcL,
          Category.id_comp ((P.mapId V).hom.toNatTrans.app ((P.map f).toFunctor.obj y) ≫ _),
          Category.id_comp ((P.map f).toFunctor.map (φ ≫ (P.mapId U).inv.toNatTrans.app y) ≫ _),
          Category.assoc, Category.assoc, Category.assoc,
          Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
          ← CategoryTheory.Functor.map_comp_assoc, Category.assoc φ, hinvU,
          Category.comp_id φ, eqToHom_trans]
      have hc := coconeDescentMap_congr ρ X Z A c hsq
      have hL : (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.map f).toFunctor.map φ)) ≫
          (Z.val.mapId V).hom.toNatTrans.app _) ≫
          coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y) =
          coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.map f).toFunctor.map φ) ≫ coconeMCart ρ X A f y) ≫
            eqToHom (by dsimp only [coconeMVert_def, coconeMCart_def]; simp) := by
        rw [coconeDescentMap_comp]
        have hmc : (Z.val.mapComp f (𝟙 V)).inv.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩) ≫
            eqToHom (by simp) =
            (Z.val.mapId V).hom.toNatTrans.app
              ((Z.val.map f).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)) := by
          have := Z.val.mapComp_id_right_inv_app f (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)
          simpa [coconeMapTwo_app_eq_eqToHom] using this
        change (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.map f).toFunctor.map φ)) ≫
            (Z.val.mapId V).hom.toNatTrans.app _) ≫
            coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y) =
          (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.map f).toFunctor.map φ)) ≫
            (Z.val.map (𝟙 V)).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y)) ≫
            (Z.val.mapComp f (𝟙 V)).inv.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)) ≫
            eqToHom (by dsimp only [coconeMCart]; simp; rfl)
        rw [Category.assoc, Category.assoc, Category.assoc, hmc]
        have hnat := (Z.val.mapId V).hom.toNatTrans.naturality
          (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y))
        change (Z.val.map (𝟙 V)).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y)) ≫
            (Z.val.mapId V).hom.toNatTrans.app
              ((Z.val.map f).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)) =
          (Z.val.mapId V).hom.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨V.as.unop, (P.map f).toFunctor.obj y⟩) ≫
            coconeDescentMap ρ X Z A c (coconeMCart ρ X A f y) at hnat
        rw [hnat]
      have hR : coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x) ≫
          (Z.val.map f).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ) ≫
            (Z.val.mapId U).hom.toNatTrans.app _) =
          coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x ≫ coconeMVert ρ X A φ) ≫
            eqToHom (by dsimp only [coconeMVert_def, coconeMCart_def]; simp; rfl) := by
        rw [coconeDescentMap_comp]
        have hmc : (Z.val.mapComp (𝟙 U) f).inv.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩) ≫
            eqToHom (by simp) =
            (Z.val.map f).toFunctor.map ((Z.val.mapId U).hom.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)) := by
          have := Z.val.mapComp_id_left_inv_app f (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)
          simpa [coconeMapTwo_app_eq_eqToHom] using this
        change coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x) ≫
            (Z.val.map f).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ) ≫
              (Z.val.mapId U).hom.toNatTrans.app _) =
          (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x) ≫
            (Z.val.map f).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ)) ≫
            (Z.val.mapComp (𝟙 U) f).inv.toNatTrans.app
              (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)) ≫ eqToHom (by simp)
        rw [Category.assoc, Category.assoc, hmc, CategoryTheory.Functor.map_comp]
      rw [hL, hR, hc, Category.assoc, eqToHom_trans]))
  naturality_naturality {U V} f g τ := by
    obtain rfl := LocallyDiscrete.eq_of_hom τ
    rw [Subsingleton.elim τ (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.Hom₂.id_app, Cat.Hom₂.id_app, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id U := by
    let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
    apply Cat.Hom₂.ext
    ext x
    change coconeDescentMap ρ X Z A c (coconeMCart ρ X A (𝟙 U) x) ≫
        (Z.val.mapId U).hom.toNatTrans.app _ =
      (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.mapId U).hom.toNatTrans.app x)) ≫
        (Z.val.mapId U).hom.toNatTrans.app _) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    have hm : coconeMCart ρ X A (𝟙 U) x = coconeMVert ρ X A ((P.mapId U).hom.toNatTrans.app x) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      dsimp only [coconeMCart, coconeMVert]
      rw [eqToHom_refl, Category.comp_id]
      exact (Cat.Hom.hom_inv_id_toNatTrans_app (P.mapId U) x).symm
    have hdm : coconeDescentMap ρ X Z A c (coconeMCart ρ X A (𝟙 U) x) =
        coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.mapId U).hom.toNatTrans.app x)) := by
      simpa using coconeDescentMap_congr ρ X Z A c hm
    rw [hdm]
    rfl
  naturality_comp {U V W} f g := by
    let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
    apply Cat.Hom₂.ext
    ext x
    change coconeDescentMap ρ X Z A c (coconeMCart ρ X A (f ≫ g) x) ≫
        (Z.val.mapComp f g).hom.toNatTrans.app _ =
      (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.mapComp f g).hom.toNatTrans.app x)) ≫
        (Z.val.mapId W).hom.toNatTrans.app _) ≫ 𝟙 _ ≫
      coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫ 𝟙 _ ≫
      (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    have hcompM : coconeMCart ρ X A (f ≫ g) x =
        coconeMVert ρ X A ((P.mapComp f g).hom.toNatTrans.app x) ≫
          coconeMCart ρ X A g ((P.map f).toFunctor.obj x) ≫ coconeMCart ρ X A f x := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [coconeMVert, coconeMCart]) ?_
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
      dsimp only [coconeMVert_def, coconeMCart_def]
      have hmcR : (P.mapComp (f ≫ g) (𝟙 W)).inv.toNatTrans.app x =
          (P.mapId W).hom.toNatTrans.app ((P.map (f ≫ g)).toFunctor.obj x) ≫ eqToHom (by simp) := by
        have := P.mapComp_id_right_inv_app (f ≫ g) x
        simpa [coconeMapTwo_app_eq_eqToHom] using this
      have hnat := ((P.mapId W).inv.toNatTrans.naturality ((P.mapComp f g).inv.toNatTrans.app x)).symm
      simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hnat
      have hinner :
          𝟙 ((P.map g).toFunctor.obj ((P.map f).toFunctor.obj x)) ≫
            (P.map g).toFunctor.map (𝟙 ((P.map f).toFunctor.obj x)) ≫
            (P.mapComp f g).inv.toNatTrans.app x =
          (P.mapComp f g).inv.toNatTrans.app x := by
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact Category.id_comp _
      change 𝟙 ((P.map (f ≫ g)).toFunctor.obj x) =
        (((P.mapComp f g).hom.toNatTrans.app x ≫
            (P.mapId W).inv.toNatTrans.app ((P.map f ≫ P.map g).toFunctor.obj x)) ≫
          (P.map (𝟙 W)).toFunctor.map
            (𝟙 ((P.map g).toFunctor.obj ((P.map f).toFunctor.obj x)) ≫
              (P.map g).toFunctor.map (𝟙 ((P.map f).toFunctor.obj x)) ≫
              (P.mapComp f g).inv.toNatTrans.app x) ≫
          (P.mapComp (f ≫ g) (𝟙 W)).inv.toNatTrans.app x) ≫ eqToHom (by simp)
      rw [hinner]
      simp only [Category.assoc]
      rw [reassoc_of% hnat, hmcR]
      simp only [Cat.Hom.hom_inv_id_toNatTrans_app_assoc, eqToHom_refl, Category.comp_id]
      exact (Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId W) ((P.map (f ≫ g)).toFunctor.obj x)).symm
    have hdm := coconeDescentMap_congr ρ X Z A c hcompM
    rw [hdm, coconeDescentMap_comp, coconeDescentMap_comp]
    have hmc : (Z.val.mapComp (f ≫ g) (𝟙 W)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩) ≫
        eqToHom (by simp) =
        (Z.val.mapId W).hom.toNatTrans.app
          ((Z.val.map (f ≫ g)).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)) := by
      have := Z.val.mapComp_id_right_inv_app (f ≫ g) (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)
      simpa [coconeMapTwo_app_eq_eqToHom] using this
    change ((coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.mapComp f g).hom.toNatTrans.app x)) ≫
        (Z.val.map (𝟙 W)).toFunctor.map
          (coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫
            (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)) ≫
            (Z.val.mapComp f g).inv.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)) ≫
        (Z.val.mapComp (f ≫ g) (𝟙 W)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)) ≫
        eqToHom (by simp)) ≫
        (Z.val.mapComp f g).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩) =
      coconeDescentMap ρ X Z A c (coconeMVert ρ X A ((P.mapComp f g).hom.toNatTrans.app x)) ≫
        (Z.val.mapId W).hom.toNatTrans.app _ ≫
        coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫
        (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x))
    simp only [Category.assoc]
    rw [reassoc_of% hmc]
    have hnat := (Z.val.mapId W).hom.toNatTrans.naturality
      (coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫
        (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)) ≫
        (Z.val.mapComp f g).inv.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩))
    change (Z.val.map (𝟙 W)).toFunctor.map
        (coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫
          (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)) ≫
          (Z.val.mapComp f g).inv.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)) ≫
        (Z.val.mapId W).hom.toNatTrans.app
          ((Z.val.map (f ≫ g)).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩)) =
      (Z.val.mapId W).hom.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨W.as.unop, (P.map f ≫ P.map g).toFunctor.obj x⟩) ≫
        coconeDescentMap ρ X Z A c (coconeMCart ρ X A g ((P.map f).toFunctor.obj x)) ≫
        (Z.val.map g).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMCart ρ X A f x)) ≫
        (Z.val.mapComp f g).inv.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩) at hnat
    have hinv_hom :
        (Z.val.mapComp f g).inv.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩) ≫
          (Z.val.mapComp f g).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩) =
        𝟙 ((Z.val.map g).toFunctor.obj ((Z.val.map f).toFunctor.obj
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩))) :=
      Cat.Hom.inv_hom_id_toNatTrans_app (Z.val.mapComp f g) _
    rw [reassoc_of% hnat, hinv_hom]
    erw [Category.comp_id]

/-- The explicitly descended morphism satisfies `IsTorsorQuotientCoconeEvaluation`. -/
theorem torsorQuotientCoconeDescentMap_isEvaluation {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    IsTorsorQuotientCoconeEvaluation ρ X Z A c
      (torsorQuotientCoconeDescentMap ρ X Z A c) := by
  rw [isTorsorQuotientCoconeEvaluation_coconePost_iff]
  refine ⟨coconeDescentChi ρ X Z A c, coconeDescentChi_base ρ X Z A c,
    coconeDescentChi_label ρ X Z A c, ?_⟩
  intro t t' m l
  cases t with | mk tb tf =>
  cases t' with | mk t'b t'f =>
  let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
  let U₀ : LocallyDiscrete (Over S)ᵒᵖ := ⟨op tb⟩
  let mVert : (⟨tb, tf⟩ : P.CoGrothendieck) ⟶
      ⟨tb, (P.map m.base.op.toLoc).toFunctor.obj t'f⟩ :=
    ⟨𝟙 tb, m.fiber ≫ (P.mapId U₀).inv.toNatTrans.app _⟩
  let mCart : (⟨tb, (P.map m.base.op.toLoc).toFunctor.obj t'f⟩ : P.CoGrothendieck) ⟶ ⟨t'b, t'f⟩ :=
    ⟨m.base, 𝟙 _⟩
  have hm_eq : m = mVert ≫ mCart := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [mVert, mCart]) ?_
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
    dsimp only [mVert, mCart]
    have hmcR : (P.mapComp m.base.op.toLoc (𝟙 U₀)).inv.toNatTrans.app t'f =
        (P.mapId U₀).hom.toNatTrans.app ((P.map m.base.op.toLoc).toFunctor.obj t'f) ≫
          eqToHom (by rw [Category.comp_id]; rfl) := by
      have := P.mapComp_id_right_inv_app m.base.op.toLoc t'f
      simpa [coconeMapTwo_app_eq_eqToHom] using this
    have hinvU₀ :
        (P.mapId U₀).inv.toNatTrans.app ((P.map m.base.op.toLoc).toFunctor.obj t'f) ≫
          (P.mapId U₀).hom.toNatTrans.app ((P.map m.base.op.toLoc).toFunctor.obj t'f) =
        𝟙 ((P.map m.base.op.toLoc).toFunctor.obj t'f) :=
      Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId U₀) _
    change m.fiber =
      ((m.fiber ≫ (P.mapId U₀).inv.toNatTrans.app ((P.map m.base.op.toLoc).toFunctor.obj t'f)) ≫
        (P.map (𝟙 U₀)).toFunctor.map (𝟙 ((P.map m.base.op.toLoc).toFunctor.obj t'f)) ≫
        (P.mapComp m.base.op.toLoc (𝟙 U₀)).inv.toNatTrans.app t'f) ≫
      eqToHom (by rw [Category.comp_id])
    rw [CategoryTheory.Functor.map_id, hmcR, Category.id_comp]
    simp only [Category.assoc, eqToHom_refl, Category.comp_id]
    rw [hinvU₀, Category.comp_id]
  have hfib_eq : ((Pseudofunctor.CoGrothendieck.map
        (torsorQuotientCoconeDescentMap ρ X Z A c)).map m).fiber =
      coconeDescentMap ρ X Z A c m := by
    have hdm := coconeDescentMap_congr ρ X Z A c hm_eq
    change (coconeDescentMap ρ X Z A c mVert ≫
        (Z.val.mapId U₀).hom.toNatTrans.app _) ≫
        coconeDescentMap ρ X Z A c mCart = coconeDescentMap ρ X Z A c m
    rw [hdm, coconeDescentMap_comp]
    have hmc : (Z.val.mapComp m.base.op.toLoc (𝟙 U₀)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩) ≫
        eqToHom (by rw [Category.comp_id]; rfl) =
        (Z.val.mapId U₀).hom.toNatTrans.app
          ((Z.val.map m.base.op.toLoc).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩)) := by
      have := Z.val.mapComp_id_right_inv_app m.base.op.toLoc (coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩)
      simpa [coconeMapTwo_app_eq_eqToHom] using this
    change (coconeDescentMap ρ X Z A c mVert ≫
        (Z.val.mapId U₀).hom.toNatTrans.app _) ≫
        coconeDescentMap ρ X Z A c mCart =
      (coconeDescentMap ρ X Z A c mVert ≫
        (Z.val.map (𝟙 U₀)).toFunctor.map (coconeDescentMap ρ X Z A c mCart) ≫
        (Z.val.mapComp m.base.op.toLoc (𝟙 U₀)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩)) ≫
        eqToHom (by dsimp only [mCart]; rw [Category.comp_id])
    rw [Category.assoc, Category.assoc, Category.assoc, hmc]
    have hnat := (Z.val.mapId U₀).hom.toNatTrans.naturality
      (coconeDescentMap ρ X Z A c mCart)
    change (Z.val.map (𝟙 U₀)).toFunctor.map (coconeDescentMap ρ X Z A c mCart) ≫
        (Z.val.mapId U₀).hom.toNatTrans.app
          ((Z.val.map m.base.op.toLoc).toFunctor.obj (coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩)) =
      (Z.val.mapId U₀).hom.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨tb, (P.map m.base.op.toLoc).toFunctor.obj t'f⟩) ≫
        coconeDescentMap ρ X Z A c mCart at hnat
    rw [hnat]
  have hrev : (⟨((Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X Z A c)).map m).base.op,
        inv ((Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X Z A c)).map m).fiber⟩ :
      (⟨op t'b, coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩⟩ : Z.val.Grothendieck) ⟶
        ⟨op tb, coconeDescentObj ρ X Z A c ⟨tb, tf⟩⟩) =
      ⟨m.base.op, inv (coconeDescentMap ρ X Z A c m)⟩ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp, hfib_eq]
  change (⟨((Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X Z A c)).map m).base.op,
        inv ((Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X Z A c)).map m).fiber⟩ :
      (⟨op t'b, coconeDescentObj ρ X Z A c ⟨t'b, t'f⟩⟩ : Z.val.Grothendieck) ⟶
        ⟨op tb, coconeDescentObj ρ X Z A c ⟨tb, tf⟩⟩) ≫
      coconeDescentChi ρ X Z A c ⟨tb, tf⟩ l ≫ _ = _
  rw [hrev]
  exact coconeDescentMap_spec ρ X Z A c m l

end HodgeAtoms.Stack
