module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced.api

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- The locally forced values are equivariant for every carrier identification, not only for
the identification of their own covering arrow. -/
@[blueprint "descended_forced_equivariant"]
theorem descendedForcedEquivariant (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        Torsor.pullback J A f₁ (localTorsor i₁) ≅
          Torsor.pullback J A f₂ (localTorsor i₂))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom.hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier))
    (f : R.arrows.category) (T : Over f.obj.left)
    (hT : R.arrows ((Over.map f.obj.hom).obj T).hom)
    (a : (A.over f.obj.left).obj.obj (op T))
    (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op T)) :
    (carrierIso f).hom.hom.app (op T)
        (descendedForced J A R carrier localTorsor carrierIso hT a p) =
      abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op T) (Multiplicative.ofAdd a) •
        (carrierIso f).hom.hom.app (op T) p := by
  -- The forced value is computed on the composite arrow `T.hom ≫ f.hom`.
  -- Carrier compatibility along `𝟙` and `T.hom` moves it onto `f`, and the
  -- torsor isomorphism preserves the action.
  let Z : Over U := (Over.map f.obj.hom).obj T
  let W : Over Z.left := Over.mk (𝟙 Z.left)
  let iZ : R.arrows.category := R.arrows.categoryMk Z.hom hT
  set s : (Over.map Z.hom).obj W ≅ Z := Over.isoMk (Iso.refl Z.left) rfl with hs
  set gY : ((abelianSheafToGrpSheaf (J.over Z.left)).obj (A.over Z.left)).obj.obj (op W) :=
    abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op W) (Multiplicative.ofAdd a)
  set gT : ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)).obj.obj
      (op T) :=
    abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op T) (Multiplicative.ofAdd a)
  have hOwn : (carrierIso iZ).hom.hom.app (op W)
      (carrier.obj.map s.hom.op
        (descendedForced J A R carrier localTorsor carrierIso hT a p)) =
      gY • (carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op p) := by
    have hcollapse : ∀ y : carrier.obj.obj (op ((Over.map Z.hom).obj W)),
        carrier.obj.map s.hom.op (carrier.obj.map s.inv.op y) = y := by
      intro y
      rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id]
      simp
    have hcancel : ∀ z : (localTorsor iZ).sheaf.obj.obj (op W),
        (carrierIso iZ).hom.hom.app (op W) ((carrierIso iZ).inv.hom.app (op W) z) = z := by
      intro z
      have hNat : (carrierIso iZ).inv.hom ≫ (carrierIso iZ).hom.hom = 𝟙 _ :=
        congrArg (fun α : ((localTorsor iZ).sheaf ⟶ (localTorsor iZ).sheaf) => α.hom)
          (Iso.inv_hom_id (carrierIso iZ))
      have hApp := congrArg (fun β : _ => β.app (op W)) hNat
      calc (carrierIso iZ).hom.hom.app (op W) ((carrierIso iZ).inv.hom.app (op W) z)
          = (((carrierIso iZ).inv.hom ≫ (carrierIso iZ).hom.hom).app (op W)) z := by
            rw [NatTrans.comp_app_apply]
        _ = z := by
            rw [hApp]; rfl
    erw [descendedForced_def, ← hs]
    erw [hcollapse, hcancel]
  have hf₁ : (𝟙 Z.left) ≫ Z.hom = Z.hom := Category.id_comp _
  have hf₂ : T.hom ≫ f.obj.hom = Z.hom := rfl
  set ψ₁ : (Over.map (𝟙 Z.left)).obj W ⟶ W :=
    Over.homMk (𝟙 Z.left) (by
      have hW : W.hom = 𝟙 Z.left := rfl
      have hmap : ((Over.map (𝟙 Z.left)).obj W).hom = W.hom ≫ 𝟙 Z.left := rfl
      rw [hW, hmap, hW]) with hψ₁def
  set φiso : (Over.map T.hom).obj W ≅ T :=
    Over.isoMk (Iso.refl Z.left) (by
      change (𝟙 Z.left) ≫ T.hom = W.hom ≫ T.hom
      have hW : W.hom = 𝟙 Z.left := rfl
      rw [hW]) with hφdef
  have hmapcomp : ∀ {D : Type (max u v)} [Category.{v} D] (F : Dᵒᵖ ⥤ Type w) {X Y Z : D}
      (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y) (d : F.obj (op X)),
      F.map (γ₁.op ≫ γ₂.op) d = F.map γ₂.op (F.map γ₁.op d) := by
    intro D _ F X Y Z γ₁ γ₂ d
    rw [Functor.map_comp]; rfl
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
  have hTransport : ∀ x : carrier.obj.obj (op Z),
      (carrierIso f).hom.hom.app (op ((Over.map T.hom).obj W))
        (carrier.obj.map ((Over.mapComp T.hom f.obj.hom).inv.app W).op
          (carrier.obj.map s.hom.op x)) =
      (comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom.hom.app (op W)
        ((localTorsor iZ).sheaf.obj.map ψ₁.op
          ((carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op x))) := by
    intro x
    set ξ : carrier.obj.obj (op ((Over.map ((𝟙 Z.left) ≫ Z.hom)).obj W)) :=
      carrier.obj.map
        ((Over.mapCongr ((𝟙 Z.left) ≫ Z.hom) (T.hom ≫ f.obj.hom)
          (hf₁.trans hf₂.symm)).hom.app W).op
        (carrier.obj.map s.hom.op x) with hξdef
    have hC := carrierIso_compatible (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂
    have hCapp := congrArg (fun α => α.hom.app (op W) ξ) hC
    have hRHS : ((J.overMapPullbackCongr (Type w) (hf₁.trans hf₂.symm)).hom.app carrier).hom.app
          (op W) ξ = carrier.obj.map s.hom.op x := by
      rw [GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app, hξdef]
      exact (hcollapse2 carrier.obj
        ((Over.mapCongr ((𝟙 Z.left) ≫ Z.hom) (T.hom ≫ f.obj.hom)
          (hf₁.trans hf₂.symm)).hom.app W)
        ((Over.mapCongr ((𝟙 Z.left) ≫ Z.hom) (T.hom ≫ f.obj.hom)
          (hf₁.trans hf₂.symm)).inv.app W)
        (carrier.obj.map s.hom.op x)).trans (by
          rw [Iso.inv_hom_id_app]; simp)
    have hstep2 : ∀ y : ((J.overMapPullback (Type w) Z.hom).obj carrier).obj.obj
          (op ((Over.map (𝟙 Z.left)).obj W)),
        ((J.overMapPullback (Type w) (𝟙 Z.left)).map (carrierIso iZ).hom).hom.app (op W) y =
          (carrierIso iZ).hom.hom.app (op ((Over.map (𝟙 Z.left)).obj W)) y :=
      fun y => rfl
    have hstep4 : ∀ y : (localTorsor f).sheaf.obj.obj (op ((Over.map T.hom).obj W)),
        ((J.overMapPullback (Type w) T.hom).map (carrierIso f).inv).hom.app (op W) y =
          (carrierIso f).inv.hom.app (op ((Over.map T.hom).obj W)) y :=
      fun y => rfl
    have hmorphId : ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W) ≫
          ((Over.mapCongr ((𝟙 Z.left) ≫ Z.hom) (T.hom ≫ f.obj.hom)
            (hf₁.trans hf₂.symm)).hom.app W) ≫ s.hom =
        ((Over.map Z.hom).map ψ₁) ≫ s.hom := by
      apply Over.OverMorphism.ext
      simp [hs, hψ₁def]
      exact (Category.comp_id (𝟙 Z.left)).symm
    have hstep2out : (carrierIso iZ).hom.hom.app (op ((Over.map (𝟙 Z.left)).obj W))
        (carrier.obj.map ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W).op ξ) =
        (localTorsor iZ).sheaf.obj.map ψ₁.op
          ((carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op x)) := by
      have h1ξ : carrier.obj.map ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W).op ξ =
          carrier.obj.map ((Over.map Z.hom).map ψ₁).op (carrier.obj.map s.hom.op x) := by
        calc carrier.obj.map ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W).op ξ
            = carrier.obj.map
                ((((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W) ≫
                  ((Over.mapCongr ((𝟙 Z.left) ≫ Z.hom) (T.hom ≫ f.obj.hom)
                    (hf₁.trans hf₂.symm)).hom.app W) ≫ s.hom).op) x := by
              rw [hξdef]
              exact hcollapse3 carrier.obj s.hom _ _ x
          _ = carrier.obj.map ((((Over.map Z.hom).map ψ₁) ≫ s.hom).op) x := by
              rw [hmorphId]
          _ = carrier.obj.map ((Over.map Z.hom).map ψ₁).op (carrier.obj.map s.hom.op x) := by
              rw [op_comp, hmapcomp]
      rw [h1ξ]
      show (carrierIso iZ).hom.hom.app (op ((Over.map (𝟙 Z.left)).obj W))
        (((J.overMapPullback (Type w) iZ.obj.hom).obj carrier).obj.map ψ₁.op
          (carrier.obj.map s.hom.op x)) = _
      exact NatTrans.naturality_apply (carrierIso iZ).hom.hom ψ₁.op _
    have hexpand : (((J.overMapPullbackComp (Type w) (𝟙 Z.left) iZ.obj.hom).app carrier).inv ≫
          (J.overMapPullback (Type w) (𝟙 Z.left)).map (carrierIso iZ).hom ≫
          (comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom ≫
          (J.overMapPullback (Type w) T.hom).map (carrierIso f).inv ≫
          ((J.overMapPullbackComp (Type w) T.hom f.obj.hom).app carrier).hom).hom.app
          (op W) ξ =
        carrier.obj.map ((Over.mapComp T.hom f.obj.hom).hom.app W).op
          ((carrierIso f).inv.hom.app (op ((Over.map T.hom).obj W))
            ((comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom.hom.app (op W)
              ((carrierIso iZ).hom.hom.app (op ((Over.map (𝟙 Z.left)).obj W))
                (carrier.obj.map ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app W).op ξ)))) := by
      simp [GrothendieckTopology.overMapPullbackComp_inv_app_hom_app]
      rfl
    conv_lhs => rw [← hRHS, ← hCapp]
    erw [hexpand]
    erw [hcollapse2, Iso.inv_hom_id_app]
    simp
    erw [hcancelH, hstep2out]
  have hmorphφ : ((Over.mapComp T.hom f.obj.hom).inv.app W) ≫ s.hom =
      (Over.map f.obj.hom).map φiso.hom := by
    apply Over.OverMorphism.ext
    simp [hs, hφdef]
  have hNat : ∀ x : carrier.obj.obj (op Z),
      (carrierIso f).hom.hom.app (op ((Over.map T.hom).obj W))
        (carrier.obj.map ((Over.mapComp T.hom f.obj.hom).inv.app W).op
          (carrier.obj.map s.hom.op x)) =
      (localTorsor f).sheaf.obj.map φiso.hom.op
        ((carrierIso f).hom.hom.app (op T) x) := by
    intro x
    have h1 : carrier.obj.map ((Over.mapComp T.hom f.obj.hom).inv.app W).op
        (carrier.obj.map s.hom.op x) =
        carrier.obj.map ((Over.map f.obj.hom).map φiso.hom).op x := by
      rw [← Functor.map_comp_apply, ← op_comp, hmorphφ]
    rw [h1]
    show (carrierIso f).hom.hom.app (op ((Over.map T.hom).obj W))
      (((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.map φiso.hom.op x) = _
    exact NatTrans.naturality_apply (carrierIso f).hom.hom φiso.hom.op x
  have hMove : ∀ x : carrier.obj.obj (op Z),
      (localTorsor f).sheaf.obj.map φiso.hom.op
        ((carrierIso f).hom.hom.app (op T) x) =
      (comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom.hom.app (op W)
        ((localTorsor iZ).sheaf.obj.map ψ₁.op
          ((carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op x))) := by
    intro x
    rw [← hNat x, hTransport x]
  have hAtForced : (localTorsor f).sheaf.obj.map φiso.hom.op
      ((carrierIso f).hom.hom.app (op T)
        (descendedForced J A R carrier localTorsor carrierIso hT a p)) =
      (comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom.hom.app (op W)
        ((localTorsor iZ).sheaf.obj.map ψ₁.op (gY •
          (carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op p))) := by
    rw [hMove, hOwn]
  have hAtP : (localTorsor f).sheaf.obj.map φiso.hom.op
      ((carrierIso f).hom.hom.app (op T) p) =
      (comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.hom.hom.app (op W)
        ((localTorsor iZ).sheaf.obj.map ψ₁.op
          ((carrierIso iZ).hom.hom.app (op W) (carrier.obj.map s.hom.op p))) :=
    hMove p
  have hEqMaps : (localTorsor f).sheaf.obj.map φiso.hom.op
      ((carrierIso f).hom.hom.app (op T)
        (descendedForced J A R carrier localTorsor carrierIso hT a p)) =
      (localTorsor f).sheaf.obj.map φiso.hom.op
        (gT • (carrierIso f).hom.hom.app (op T) p) := by
    erw [hAtForced, (localTorsor iZ).map_smul ψ₁.op gY _]
    erw [(comparison (i₁ := iZ) (i₂ := f) Z.hom (𝟙 Z.left) T.hom hf₁ hf₂).hom.map_smul (op W) _ _]
    erw [← hAtP]
    erw [(localTorsor f).map_smul φiso.hom.op gT _]
    rfl
  have hCancel := congrArg ((localTorsor f).sheaf.obj.map φiso.inv.op) hEqMaps
  simp only [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
    Functor.map_id_apply] at hCancel
  exact hCancel

end HodgeAtoms.Stack
