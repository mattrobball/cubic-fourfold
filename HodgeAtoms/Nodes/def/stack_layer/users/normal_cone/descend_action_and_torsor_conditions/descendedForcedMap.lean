module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced.api
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- The locally forced values are compatible with restriction along maps of covering objects. -/
@[blueprint "descended_forced_map"]
theorem descendedForcedMap (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (localTorsor i₁).sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (localTorsor i₂).sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : (localTorsor i₁).sheaf.obj.obj (op ((Over.map f₁).obj W))),
        (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
              (Multiplicative.ofAdd a) • p) =
          @HSMul.hSMul _ ((localTorsor i₂).sheaf.obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
            (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
              (Multiplicative.ofAdd a))
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier))
    {Z Z' : Over U} (u : Z' ⟶ Z)
    (hZ : R.arrows Z.hom) (hZ' : R.arrows Z'.hom)
    (aZ : (A.over Z.left).obj.obj (op (Over.mk (𝟙 Z.left))))
    (pZ : carrier.obj.obj (op Z)) :
    carrier.obj.map u.op (descendedForced J A R carrier localTorsor carrierIso hZ aZ pZ) =
      descendedForced J A R carrier localTorsor carrierIso hZ'
        ((A.over Z.left).obj.map
          (Over.homMk (U := Over.mk u.left) (V := Over.mk (𝟙 Z.left)) u.left (by simp)).op aZ)
        (carrier.obj.map u.op pZ) := by
  have h1 : ∀ {X : Over U} (hX : R.arrows X.hom)
      (aX : (A.over X.left).obj.obj (op (Over.mk (𝟙 X.left))))
      (pX : carrier.obj.obj (op X)),
      (carrierIso (R.arrows.categoryMk X.hom hX)).hom.hom.app (op (Over.mk (𝟙 X.left)))
        (carrier.obj.map
          (((Over.isoMk (Iso.refl X.left) rfl) :
            (Over.map X.hom).obj (Over.mk (𝟙 X.left)) ≅ X).hom.op)
          (descendedForced J A R carrier localTorsor carrierIso hX aX pX)) =
        abelianSheafToGrpSheafObjEquiv (A.over X.left) (op (Over.mk (𝟙 X.left)))
            (Multiplicative.ofAdd aX) •
          (carrierIso (R.arrows.categoryMk X.hom hX)).hom.hom.app (op (Over.mk (𝟙 X.left)))
            (carrier.obj.map
              (((Over.isoMk (Iso.refl X.left) rfl) :
                (Over.map X.hom).obj (Over.mk (𝟙 X.left)) ≅ X).hom.op) pX) := by
    intro X hX aX pX
    set s : (Over.map X.hom).obj (Over.mk (𝟙 X.left)) ≅ X :=
      Over.isoMk (Iso.refl X.left) rfl with hs
    have hcollapse : ∀ y : carrier.obj.obj (op ((Over.map X.hom).obj (Over.mk (𝟙 X.left)))),
        carrier.obj.map s.hom.op (carrier.obj.map s.inv.op y) = y := by
      intro y
      have h1 : carrier.obj.map (s.inv.op ≫ s.hom.op) y =
          carrier.obj.map s.hom.op (carrier.obj.map s.inv.op y) := by
        rw [Functor.map_comp]; rfl
      rw [← h1, ← op_comp, Iso.hom_inv_id]
      simp
    have hcancel : ∀ {F G : Sheaf (J.over X.left) (Type w)} (τ : F ≅ G)
        (Y : (Over X.left)ᵒᵖ) (z : G.obj.obj Y),
        τ.hom.hom.app Y (τ.inv.hom.app Y z) = z := by
      intro F G τ Y z
      have hNat : τ.inv.hom ≫ τ.hom.hom = 𝟙 _ :=
        congrArg (fun α : (G ⟶ G) => α.hom) (Iso.inv_hom_id τ)
      have hApp := congrArg (fun β : _ => β.app Y) hNat
      calc τ.hom.hom.app Y (τ.inv.hom.app Y z)
          = ((τ.inv.hom ≫ τ.hom.hom).app Y) z := by
            rw [NatTrans.comp_app_apply]
      _ = z := by
            rw [hApp]; rfl
    rw [descendedForced_def, ← hs]
    erw [hcollapse, hcancel]
  have hmapcomp : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w) {X Y Z : D}
      (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (d : F.obj (op X)),
      F.map (γ₁.op ≫ γ₂.op) d = F.map γ₂.op (F.map γ₁.op d) := by
    intro D _ F X Y Z γ₁ γ₂ d
    rw [Functor.map_comp]; rfl
  have hcancelI : ∀ {D : Type (max u v)} [Category.{v} D] {J' : GrothendieckTopology D}
      {F G : Sheaf J' (Type w)} (τ : F ≅ G) (Y : Dᵒᵖ) (z : F.obj.obj Y),
      τ.inv.hom.app Y (τ.hom.hom.app Y z) = z := by
    intro D _ J' F G τ Y z
    have hNat : τ.hom.hom ≫ τ.inv.hom = 𝟙 _ :=
      congrArg (fun α : (F ⟶ F) => α.hom) (Iso.hom_inv_id τ)
    have hApp := congrArg (fun β : _ => β.app Y) hNat
    calc τ.inv.hom.app Y (τ.hom.hom.app Y z)
        = ((τ.hom.hom ≫ τ.inv.hom).app Y) z := by
          rw [NatTrans.comp_app_apply]
    _ = z := by
          rw [hApp]; rfl
  have hcancelH : ∀ {D : Type (max u v)} [Category.{v} D] {J' : GrothendieckTopology D}
      {F G : Sheaf J' (Type w)} (τ : F ≅ G) (Y : Dᵒᵖ) (z : G.obj.obj Y),
      τ.hom.hom.app Y (τ.inv.hom.app Y z) = z := by
    intro D _ J' F G τ Y z
    have hNat : τ.inv.hom ≫ τ.hom.hom = 𝟙 _ :=
      congrArg (fun α : (G ⟶ G) => α.hom) (Iso.inv_hom_id τ)
    have hApp := congrArg (fun β : _ => β.app Y) hNat
    calc τ.hom.hom.app Y (τ.inv.hom.app Y z)
        = ((τ.inv.hom ≫ τ.hom.hom).app Y) z := by
          rw [NatTrans.comp_app_apply]
    _ = z := by
          rw [hApp]; rfl
  have hf₁ : (𝟙 Z'.left) ≫ Z'.hom = Z'.hom := Category.id_comp _
  have hf₂ : u.left ≫ Z.hom = Z'.hom := u.w
  set ψ₁ : (Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left)) ⟶ Over.mk (𝟙 Z'.left) :=
    Over.homMk (𝟙 Z'.left) (by simp) with hψ₁def
  set φ₂ : (Over.map u.left).obj (Over.mk (𝟙 Z'.left)) ⟶ Over.mk (𝟙 Z.left) :=
    Over.homMk u.left (by simp) with hφ₂def
  set ρiso : (Over.map (u.left ≫ Z.hom)).obj (Over.mk (𝟙 Z'.left)) ≅ Z' :=
    Over.isoMk (Iso.refl Z'.left) (by simp [u.w]) with hρdef
  set a' : (A.over Z.left).obj.obj (op (Over.mk u.left)) :=
    (A.over Z.left).obj.map
      (Over.homMk (U := Over.mk u.left) (V := Over.mk (𝟙 Z.left)) u.left (by simp)).op aZ with ha'def
  set p' : carrier.obj.obj (op Z') := carrier.obj.map u.op pZ with hp'def
  have h2 : ∀ x : carrier.obj.obj (op Z'),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
        (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
            (Over.mk (𝟙 Z'.left))).op
          (carrier.obj.map ρiso.hom.op x)) =
        (comparison (i₁ := R.arrows.categoryMk Z'.hom hZ')
          (i₂ := R.arrows.categoryMk Z.hom hZ) Z'.hom (𝟙 Z'.left) u.left hf₁ hf₂).hom.hom.app
          (op (Over.mk (𝟙 Z'.left)))
          ((localTorsor (R.arrows.categoryMk Z'.hom hZ')).sheaf.obj.map ψ₁.op
            ((carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
              (op (Over.mk (𝟙 Z'.left)))
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z'.left) rfl) :
                  (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x))) := by
    intro x
    have hcollapse2 : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w)
        {X Y Z : D} (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (d : F.obj (op X)),
        F.map γ₂.op (F.map γ₁.op d) = F.map ((γ₂ ≫ γ₁).op) d := by
      intro D _ F X Y Z γ₁ γ₂ d
      rw [← hmapcomp, ← op_comp]
    have hcollapse3 : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w)
        {X Y Z W : D} (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (γ₃ : W ⟶ Z) (d : F.obj (op X)),
        F.map γ₃.op (F.map γ₂.op (F.map γ₁.op d)) = F.map ((γ₃ ≫ γ₂ ≫ γ₁).op) d := by
      intro D _ F X Y Z W γ₁ γ₂ γ₃ d
      rw [hcollapse2 F γ₁ γ₂ d, hcollapse2 F (γ₂ ≫ γ₁) γ₃ d, ← Category.assoc]
    set ξ : carrier.obj.obj (op ((Over.map ((𝟙 Z'.left) ≫ Z'.hom)).obj
        (Over.mk (𝟙 Z'.left)))) :=
      carrier.obj.map
        ((Over.mapCongr ((𝟙 Z'.left) ≫ Z'.hom) (u.left ≫ Z.hom)
          (hf₁.trans hf₂.symm)).hom.app (Over.mk (𝟙 Z'.left))).op
        (carrier.obj.map ρiso.hom.op x) with hξdef
    have hC := carrierIso_compatible (i₁ := R.arrows.categoryMk Z'.hom hZ')
      (i₂ := R.arrows.categoryMk Z.hom hZ) Z'.hom (𝟙 Z'.left) u.left hf₁ hf₂
    have hCapp := congrArg (fun α => α.hom.app (op (Over.mk (𝟙 Z'.left))) ξ) hC
    have hRHS : ((J.overMapPullbackCongr (Type w) (hf₁.trans hf₂.symm)).hom.app carrier).hom.app
          (op (Over.mk (𝟙 Z'.left))) ξ =
        carrier.obj.map ρiso.hom.op x := by
      rw [GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app, hξdef]
      exact (hcollapse2 carrier.obj
        ((Over.mapCongr ((𝟙 Z'.left) ≫ Z'.hom) (u.left ≫ Z.hom)
          (hf₁.trans hf₂.symm)).hom.app (Over.mk (𝟙 Z'.left)))
        ((Over.mapCongr ((𝟙 Z'.left) ≫ Z'.hom) (u.left ≫ Z.hom)
          (hf₁.trans hf₂.symm)).inv.app (Over.mk (𝟙 Z'.left)))
        (carrier.obj.map ρiso.hom.op x)).trans (by
          rw [Iso.inv_hom_id_app]; simp)
    have hstep2 : ∀ y : ((J.overMapPullback (Type w) Z'.hom).obj carrier).obj.obj
          (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left)))),
        ((J.overMapPullback (Type w) (𝟙 Z'.left)).map
            (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom).hom.app
            (op (Over.mk (𝟙 Z'.left))) y =
          (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
            (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left)))) y :=
      fun y => rfl
    have hstep4 : ∀ y : (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.obj
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))),
        ((J.overMapPullback (Type w) u.left).map
            (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv).hom.app
            (op (Over.mk (𝟙 Z'.left))) y =
          (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) y :=
      fun y => rfl
    have hmorph : ((Over.mapComp (𝟙 Z'.left) Z'.hom).inv.app (Over.mk (𝟙 Z'.left))) ≫
          ((Over.mapCongr ((𝟙 Z'.left) ≫ Z'.hom) (u.left ≫ Z.hom)
            (hf₁.trans hf₂.symm)).hom.app (Over.mk (𝟙 Z'.left))) ≫ ρiso.hom =
        ((Over.map Z'.hom).map ψ₁) ≫
          (((Over.isoMk (Iso.refl Z'.left) rfl) :
            (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom) := by
      apply Over.OverMorphism.ext
      simp [hρdef, hψ₁def]
    have hstep2out : (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
          (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left))))
        (carrier.obj.map ((Over.mapComp (𝟙 Z'.left) Z'.hom).inv.app
          (Over.mk (𝟙 Z'.left))).op ξ) =
        (localTorsor (R.arrows.categoryMk Z'.hom hZ')).sheaf.obj.map ψ₁.op
          ((carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
            (op (Over.mk (𝟙 Z'.left)))
            (carrier.obj.map
              (((Over.isoMk (Iso.refl Z'.left) rfl) :
                (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x)) := by
      have h1ξ : carrier.obj.map ((Over.mapComp (𝟙 Z'.left) Z'.hom).inv.app
            (Over.mk (𝟙 Z'.left))).op ξ =
          carrier.obj.map ((Over.map Z'.hom).map ψ₁).op
            (carrier.obj.map
              (((Over.isoMk (Iso.refl Z'.left) rfl) :
                (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x) := by
        calc carrier.obj.map ((Over.mapComp (𝟙 Z'.left) Z'.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op ξ
            = carrier.obj.map
                ((((Over.mapComp (𝟙 Z'.left) Z'.hom).inv.app (Over.mk (𝟙 Z'.left))) ≫
                  ((Over.mapCongr ((𝟙 Z'.left) ≫ Z'.hom) (u.left ≫ Z.hom)
                    (hf₁.trans hf₂.symm)).hom.app (Over.mk (𝟙 Z'.left))) ≫
                  ρiso.hom).op) x := by
              rw [hξdef]
              exact hcollapse3 carrier.obj ρiso.hom _ _ x
        _ = carrier.obj.map
              ((((Over.map Z'.hom).map ψ₁) ≫
                (((Over.isoMk (Iso.refl Z'.left) rfl) :
                  (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom)).op) x := by
              rw [hmorph]
        _ = carrier.obj.map ((Over.map Z'.hom).map ψ₁).op
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z'.left) rfl) :
                  (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x) := by
              rw [op_comp, hmapcomp]
      rw [h1ξ]
      show (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
          (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left))))
        (((J.overMapPullback (Type w) (R.arrows.categoryMk Z'.hom hZ').obj.hom).obj
          carrier).obj.map ψ₁.op
          (carrier.obj.map
            (((Over.isoMk (Iso.refl Z'.left) rfl) :
              (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x)) = _
      exact NatTrans.naturality_apply (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom
        ψ₁.op (carrier.obj.map
          (((Over.isoMk (Iso.refl Z'.left) rfl) :
            (Over.map Z'.hom).obj (Over.mk (𝟙 Z'.left)) ≅ Z').hom.op) x)
    have hexpand : (((J.overMapPullbackComp (Type w) (𝟙 Z'.left)
            (R.arrows.categoryMk Z'.hom hZ').obj.hom).app carrier).inv ≫
          (J.overMapPullback (Type w) (𝟙 Z'.left)).map
            (carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom ≫
          (comparison (i₁ := R.arrows.categoryMk Z'.hom hZ')
            (i₂ := R.arrows.categoryMk Z.hom hZ) Z'.hom (𝟙 Z'.left) u.left hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) u.left).map
            (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv ≫
          ((J.overMapPullbackComp (Type w) u.left
            (R.arrows.categoryMk Z.hom hZ).obj.hom).app carrier).hom).hom.app
          (op (Over.mk (𝟙 Z'.left))) ξ =
        carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
            (Over.mk (𝟙 Z'.left))).op
          ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            ((comparison (i₁ := R.arrows.categoryMk Z'.hom hZ')
              (i₂ := R.arrows.categoryMk Z.hom hZ) Z'.hom (𝟙 Z'.left) u.left hf₁ hf₂).hom.hom.app
              (op (Over.mk (𝟙 Z'.left)))
              ((carrierIso (R.arrows.categoryMk Z'.hom hZ')).hom.hom.app
                (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left))))
                (carrier.obj.map ((Over.mapComp (𝟙 Z'.left)
                    (R.arrows.categoryMk Z'.hom hZ').obj.hom).inv.app
                  (Over.mk (𝟙 Z'.left))).op ξ)))) := by
      simp [GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
        GrothendieckTopology.overMapPullbackComp_hom_app_hom_app]
      rfl
    rw [← hRHS, ← hCapp]
    erw [hexpand]
    erw [hcollapse2, Iso.inv_hom_id_app]
    simp
    erw [hcancelH, hstep2out]
  have hcollapse2 : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w)
      {X Y Z : D} (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (d : F.obj (op X)),
      F.map γ₂.op (F.map γ₁.op d) = F.map ((γ₂ ≫ γ₁).op) d := by
    intro D _ F X Y Z γ₁ γ₂ d
    rw [← hmapcomp, ← op_comp]
  have hcollapse3 : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w)
      {X Y Z W : D} (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (γ₃ : W ⟶ Z) (d : F.obj (op X)),
      F.map γ₃.op (F.map γ₂.op (F.map γ₁.op d)) = F.map ((γ₃ ≫ γ₂ ≫ γ₁).op) d := by
    intro D _ F X Y Z W γ₁ γ₂ γ₃ d
    rw [hcollapse2 F γ₁ γ₂ d, hcollapse2 F (γ₂ ≫ γ₁) γ₃ d, ← Category.assoc]
  have hΨstep : ∀ t : carrier.obj.obj (op Z),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
        (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
            (Over.mk (𝟙 Z'.left))).op
          (carrier.obj.map ρiso.hom.op (carrier.obj.map u.op t))) =
        (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
          ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
            (carrier.obj.map
              (((Over.isoMk (Iso.refl Z.left) rfl) :
                (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) t)) := by
    intro t
    have hmorph2 : ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
          (Over.mk (𝟙 Z'.left))) ≫ ρiso.hom ≫ u =
        ((Over.map Z.hom).map φ₂) ≫
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom) := by
      apply Over.OverMorphism.ext
      simp [hρdef, hφ₂def]
    calc (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op
            (carrier.obj.map ρiso.hom.op (carrier.obj.map u.op t)))
        = (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            (carrier.obj.map
              ((((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                  (Over.mk (𝟙 Z'.left))) ≫ ρiso.hom ≫ u).op) t) := by
          congr 1
          exact hcollapse3 carrier.obj u ρiso.hom _ t
    _ = (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            (carrier.obj.map
              ((((Over.map Z.hom).map φ₂) ≫
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom)).op) t) := by
          rw [hmorph2]
    _ = (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            (carrier.obj.map ((Over.map Z.hom).map φ₂).op
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) t)) := by
          rw [op_comp, hmapcomp]
    _ = (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
          ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
            (carrier.obj.map
              (((Over.isoMk (Iso.refl Z.left) rfl) :
                (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) t)) := by
          show (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
              (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            ((((J.overMapPullback (Type w) (R.arrows.categoryMk Z.hom hZ).obj.hom).obj
              carrier).obj.map φ₂.op
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) t))) = _
          exact NatTrans.naturality_apply (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom
            φ₂.op _
  have hΨp' : (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
        (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
      (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
          (Over.mk (𝟙 Z'.left))).op
        (carrier.obj.map ρiso.hom.op p')) =
      (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
          (carrier.obj.map
            (((Over.isoMk (Iso.refl Z.left) rfl) :
              (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) pZ)) := by
    rw [hp'def]
    exact hΨstep pZ
  have hAφ₂ : (A.over Z.left).obj.map φ₂.op aZ = a' := by
    simp [hφ₂def, ha'def]
    rfl
  have hgroup : ((abelianSheafToGrpSheaf (J.over Z.left)).obj (A.over Z.left)).obj.map φ₂.op
        (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
          (Multiplicative.ofAdd aZ)) =
      abelianSheafToGrpSheafObjEquiv (A.over Z.left)
        (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) (Multiplicative.ofAdd a') := by
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp [hφ₂def, ha'def]
    rfl
  have hΨL : (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
        (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
      (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
          (Over.mk (𝟙 Z'.left))).op
        (carrier.obj.map ρiso.hom.op
          (carrier.obj.map u.op
            (descendedForced J A R carrier localTorsor carrierIso hZ aZ pZ)))) =
      abelianSheafToGrpSheafObjEquiv (A.over Z.left)
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) (Multiplicative.ofAdd a') •
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op
            (carrier.obj.map ρiso.hom.op p')) := by
    calc (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op
            (carrier.obj.map ρiso.hom.op
              (carrier.obj.map u.op
                (descendedForced J A R carrier localTorsor carrierIso hZ aZ pZ))))
        = (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op)
                (descendedForced J A R carrier localTorsor carrierIso hZ aZ pZ))) :=
          hΨstep _
    _ = (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
            (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
                (Multiplicative.ofAdd aZ) •
              (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
                (carrier.obj.map
                  (((Over.isoMk (Iso.refl Z.left) rfl) :
                    (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) pZ)) := by
          rw [h1 hZ aZ pZ]
    _ = ((abelianSheafToGrpSheaf (J.over Z.left)).obj (A.over Z.left)).obj.map φ₂.op
            (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
              (Multiplicative.ofAdd aZ)) •
          (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.map φ₂.op
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) pZ)) :=
          (localTorsor (R.arrows.categoryMk Z.hom hZ)).map_smul φ₂.op _ _
    _ = abelianSheafToGrpSheafObjEquiv (A.over Z.left)
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) (Multiplicative.ofAdd a') •
          (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
            (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                (Over.mk (𝟙 Z'.left))).op
              (carrier.obj.map ρiso.hom.op p')) := by
          rw [hgroup, ← hΨp']
  have hAψ₁ : (A.over Z'.left).obj.map ψ₁.op a' = a' := by
    simp [hψ₁def, ha'def]
    rfl
  have hgroup₁ : ((abelianSheafToGrpSheaf (J.over Z'.left)).obj (A.over Z'.left)).obj.map ψ₁.op
        (abelianSheafToGrpSheafObjEquiv (A.over Z'.left) (op (Over.mk (𝟙 Z'.left)))
          (Multiplicative.ofAdd a')) =
      abelianSheafToGrpSheafObjEquiv (A.over Z'.left)
        (op ((Over.map (𝟙 Z'.left)).obj (Over.mk (𝟙 Z'.left)))) (Multiplicative.ofAdd a') := by
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp [hψ₁def, ha'def]
    rfl
  have hΨR : (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
        (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
      (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
          (Over.mk (𝟙 Z'.left))).op
        (carrier.obj.map ρiso.hom.op
          (descendedForced J A R carrier localTorsor carrierIso hZ' a' p'))) =
      abelianSheafToGrpSheafObjEquiv (A.over Z.left)
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) (Multiplicative.ofAdd a') •
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op
            (carrier.obj.map ρiso.hom.op p')) := by
    rw [h2 (descendedForced J A R carrier localTorsor carrierIso hZ' a' p'),
      h1 hZ' a' p', (localTorsor (R.arrows.categoryMk Z'.hom hZ')).map_smul ψ₁.op _ _]
    erw [hgroup₁,
      comparison_equivariant (i₁ := R.arrows.categoryMk Z'.hom hZ')
        (i₂ := R.arrows.categoryMk Z.hom hZ) Z'.hom (𝟙 Z'.left) u.left hf₁ hf₂
        (Over.mk (𝟙 Z'.left)) a' _, ← h2 p']
    rfl
  have hinj : ∀ x y : carrier.obj.obj (op Z'),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
        (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
            (Over.mk (𝟙 Z'.left))).op
          (carrier.obj.map ρiso.hom.op x)) =
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
              (Over.mk (𝟙 Z'.left))).op
            (carrier.obj.map ρiso.hom.op y)) → x = y := by
    intro x y hxy
    have hleft : ∀ t : carrier.obj.obj (op Z'),
        carrier.obj.map ρiso.inv.op
          (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
              (Over.mk (𝟙 Z'.left))).op
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
              (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
              ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
                (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
                (carrier.obj.map
                  ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                    (Over.mk (𝟙 Z'.left))).op
                  (carrier.obj.map ρiso.hom.op t))))) = t := by
      intro t
      have hρcollapse : ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
            (Over.mk (𝟙 Z'.left))) ≫
          ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
            (Over.mk (𝟙 Z'.left))) ≫ ρiso.hom = ρiso.hom := by
        simp
      calc carrier.obj.map ρiso.inv.op
            (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
                (Over.mk (𝟙 Z'.left))).op
              ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
                (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
                ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
                  (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left))))
                  (carrier.obj.map
                    ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                      (Over.mk (𝟙 Z'.left))).op
                    (carrier.obj.map ρiso.hom.op t)))))
          = carrier.obj.map ρiso.inv.op
              (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
                  (Over.mk (𝟙 Z'.left))).op
                (carrier.obj.map
                  ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                    (Over.mk (𝟙 Z'.left))).op
                  (carrier.obj.map ρiso.hom.op t))) := by
            erw [hcancelI]
      _ = carrier.obj.map ρiso.inv.op
          (carrier.obj.map
            ((((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
                (Over.mk (𝟙 Z'.left))) ≫
              ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).inv.app
                (Over.mk (𝟙 Z'.left))) ≫ ρiso.hom).op) t) := by
            congr 1
            exact hcollapse3 carrier.obj ρiso.hom _ _ t
      _ = carrier.obj.map ρiso.inv.op (carrier.obj.map ρiso.hom.op t) := by
            rw [hρcollapse]
      _ = t := by
            rw [hcollapse2, Iso.inv_hom_id]
            simp
    have hcong := congrArg (fun z => carrier.obj.map ρiso.inv.op
      (carrier.obj.map ((Over.mapComp u.left (R.arrows.categoryMk Z.hom hZ).obj.hom).hom.app
          (Over.mk (𝟙 Z'.left))).op
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
          (op ((Over.map u.left).obj (Over.mk (𝟙 Z'.left)))) z))) hxy
    rw [hleft x, hleft y] at hcong
    exact hcong
  apply hinj
  rw [hΨL, hΨR]

end HodgeAtoms.Stack
