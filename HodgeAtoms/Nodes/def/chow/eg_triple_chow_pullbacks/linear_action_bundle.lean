module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_linearized
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory
section PointEquivalence

lemma strongTrans_app_isEquiv_of_coGrothendieck_map_isEquiv
    {C : Type v} [Category.{w} C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u₁, v₁}}
    (hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
    (α : P ⟶ Q)
    (hM : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence) (U : C) :
    (α.app ⟨op U⟩).toFunctor.IsEquivalence := by
  let M := Pseudofunctor.CoGrothendieck.map α
  have : M.IsEquivalence := hM
  let ιP := Pseudofunctor.CoGrothendieck.ι P U
  let ιQ := Pseudofunctor.CoGrothendieck.ι Q U
  have hM_ι : ∀ {x y : P.obj ⟨op U⟩} (f : x ⟶ y),
      M.map (ιP.map f) = ιQ.map ((α.app ⟨op U⟩).toFunctor.map f) := by
    intro x y f
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (α.app ⟨op U⟩).toFunctor.map (f ≫ (P.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫
        (α.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y =
      ((α.app ⟨op U⟩).toFunctor.map f ≫
        (Q.mapId ⟨op U⟩).inv.toNatTrans.app ((α.app ⟨op U⟩).toFunctor.obj y)) ≫ 𝟙 _
    have hid : (P.mapId ⟨op U⟩).inv.toNatTrans.app y ≫
        (P.mapId ⟨op U⟩).hom.toNatTrans.app y = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId ⟨op U⟩) y
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp, Category.assoc,
      ← (α.app ⟨op U⟩).toFunctor.map_comp_assoc
        ((P.mapId ⟨op U⟩).inv.toNatTrans.app y) ((P.mapId ⟨op U⟩).hom.toNatTrans.app y), hid,
      (α.app ⟨op U⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]
  have hιP_inj : ∀ {x y : P.obj ⟨op U⟩} {φ ψ : x ⟶ y},
      ιP.map φ = ιP.map ψ → φ = ψ := by
    intro x y φ ψ h1
    have h2 : φ ≫ (P.mapId ⟨op U⟩).inv.toNatTrans.app y =
        ψ ≫ (P.mapId ⟨op U⟩).inv.toNatTrans.app y := by
      have hc := Pseudofunctor.CoGrothendieck.Hom.congr h1
      change φ ≫ (P.mapId ⟨op U⟩).inv.toNatTrans.app y =
        (ψ ≫ (P.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫ eqToHom rfl at hc
      simpa only [eqToHom_refl, Category.comp_id] using hc
    have h3 := h2 =≫ ((P.mapId ⟨op U⟩).hom.toNatTrans.app y)
    simpa [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] using h3
  have hιQ_inj : ∀ {x y : Q.obj ⟨op U⟩} {φ ψ : x ⟶ y},
      ιQ.map φ = ιQ.map ψ → φ = ψ := by
    intro x y φ ψ h1
    have h2 : φ ≫ (Q.mapId ⟨op U⟩).inv.toNatTrans.app y =
        ψ ≫ (Q.mapId ⟨op U⟩).inv.toNatTrans.app y := by
      have hc := Pseudofunctor.CoGrothendieck.Hom.congr h1
      change φ ≫ (Q.mapId ⟨op U⟩).inv.toNatTrans.app y =
        (ψ ≫ (Q.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫ eqToHom rfl at hc
      simpa only [eqToHom_refl, Category.comp_id] using hc
    have h3 := h2 =≫ ((Q.mapId ⟨op U⟩).hom.toNatTrans.app y)
    simpa [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] using h3
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y φ ψ hφψ
    apply hιP_inj
    apply M.map_injective
    rw [hM_ι φ, hM_ι ψ, hφψ]
  · intro x y ψ
    let ψ' : M.obj (ιP.obj x) ⟶ M.obj (ιP.obj y) := ιQ.map ψ
    obtain ⟨φ, hφ⟩ := M.map_surjective ψ'
    have hbase : φ.base = 𝟙 U :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hφ
    obtain ⟨φv, hφv⟩ : ∃ m : x ⟶ y, ιP.map m = φ := by
      cases φ with
      | mk fb ff =>
        dsimp at hbase
        subst hbase
        let ff' : x ⟶ (P.map (𝟙 U).op.toLoc).toFunctor.obj y := ff
        refine ⟨ff' ≫ (P.mapId ⟨op U⟩).hom.toNatTrans.app y, ?_⟩
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        change (ff' ≫ (P.mapId ⟨op U⟩).hom.toNatTrans.app y) ≫
            (P.mapId ⟨op U⟩).inv.toNatTrans.app y = ff' ≫ 𝟙 _
        erw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
    refine ⟨φv, hιQ_inj ?_⟩
    rw [← hM_ι φv, hφv]
    exact hφ
  · intro y
    let pre : P.CoGrothendieck := M.objPreimage (ιQ.obj y)
    let isoPre : M.obj pre ≅ ιQ.obj y := M.objObjPreimageIso (ιQ.obj y)
    let b : U ⟶ pre.base := isoPre.inv.base
    let xU : P.obj ⟨op U⟩ := (P.map b.op.toLoc).toFunctor.obj pre.fiber
    let cart : ιP.obj xU ⟶ pre := Pseudofunctor.CoGrothendieck.cartesianLift pre.fiber b
    let compIso : M.obj (ιP.obj xU) ⟶ ιQ.obj y := M.map cart ≫ isoPre.hom
    have hcomp_base : compIso.base = 𝟙 U := by
      change b ≫ isoPre.hom.base = 𝟙 U
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base isoPre.inv_hom_id
    let f_fib : (α.app ⟨op U⟩).toFunctor.obj xU ⟶ y :=
      compIso.fiber ≫ (eqToHom (congrArg (fun f : U ⟶ U =>
          (Q.map f.op.toLoc).toFunctor.obj y) hcomp_base) :
        (Q.map compIso.base.op.toLoc).toFunctor.obj y ⟶
          (Q.map (𝟙 U).op.toLoc).toFunctor.obj y) ≫
        (Q.mapId ⟨op U⟩).hom.toNatTrans.app y
    have : IsGroupoid (Q.obj ⟨op U⟩) := hQ (op U)
    have : IsIso f_fib := IsGroupoid.all_isIso (C := Q.obj ⟨op U⟩) f_fib
    exact ⟨xU, ⟨asIso f_fib⟩⟩

private lemma subsingletonAction_coherentEquivariantMaps_unique
    {S : Scheme.{u}} (G : Grp (Over S))
    (Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    (hSub : ∀ x, Subsingleton (Q_pt.obj x))
    (hPt : ∀ x, Q_pt.obj x)
    (Q : Mod (Over S) G.X) :
    let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let Fib := ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget P_pt)).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))
    Nonempty Fib ∧ ∀ (x y : Fib), Nonempty (x ≅ y) ∧ Subsingleton (x ⟶ y) := by
  let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let lbl : SchemeActionLabels G Q ⥤ Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
    Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  let lift0 : SchemeActionLabels G Q ⥤ P_pt.Grothendieck :=
    { obj := fun u => ⟨lbl.obj u, ULift.up (Discrete.mk (hPt (lbl.obj u)))⟩
      map := fun φ => ⟨lbl.map φ, discreteCat_hom_of_eq ((hSub _).elim _ _)⟩
      map_id := fun _ =>
        Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq)
      map_comp := fun _ _ =>
        Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq) }
  refine ⟨⟨⟨lift0, rfl⟩⟩, fun x y => ?_⟩
  let W := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget P_pt)
  have hsub : Subsingleton (x ⟶ y) := by
    refine ⟨fun α β => ?_⟩
    apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext u
    have : W.IsHomLift (𝟙 lbl) α.1 := α.2
    have : W.IsHomLift (𝟙 lbl) β.1 := β.2
    have hα := congrArg (fun τ => τ.app u) (IsHomLift.fac' W (𝟙 lbl) α.1)
    have hβ := congrArg (fun τ => τ.app u) (IsHomLift.fac' W (𝟙 lbl) β.1)
    exact Pseudofunctor.Grothendieck.Hom.ext _ _ (hα.trans hβ.symm) (Discrete.hom_eq)
  refine ⟨⟨?_⟩, hsub⟩
  rcases x with ⟨xF, hxF⟩
  rcases y with ⟨yF, hyF⟩
  have hxObj : ∀ u, (xF.obj u).base = lbl.obj u := fun u => Functor.congr_obj hxF u
  have hyObj : ∀ u, (yF.obj u).base = lbl.obj u := fun u => Functor.congr_obj hyF u
  have hobj_base : ∀ u, (xF.obj u).base = (yF.obj u).base := fun u =>
    (hxObj u).trans (hyObj u).symm
  have hbase_nat : ∀ {u v : SchemeActionLabels G Q} (φ : u ⟶ v),
      (xF.map φ).base ≫ eqToHom (hobj_base v) = eqToHom (hobj_base u) ≫ (yF.map φ).base := by
    intro u v φ
    have hx : (xF.map φ).base = eqToHom (hxObj u) ≫ lbl.map φ ≫ eqToHom (hxObj v).symm :=
      Functor.congr_hom hxF φ
    have hy : (yF.map φ).base = eqToHom (hyObj u) ≫ lbl.map φ ≫ eqToHom (hyObj v).symm :=
      Functor.congr_hom hyF φ
    rw [hx, hy, Category.assoc, Category.assoc, eqToHom_trans,
      ← Category.assoc (eqToHom (hobj_base u)), eqToHom_trans]
  have hbase_nat_inv : ∀ {u v : SchemeActionLabels G Q} (φ : u ⟶ v),
      (yF.map φ).base ≫ eqToHom (hobj_base v).symm = eqToHom (hobj_base u).symm ≫ (xF.map φ).base := by
    intro u v φ
    have hx : (xF.map φ).base = eqToHom (hxObj u) ≫ lbl.map φ ≫ eqToHom (hxObj v).symm :=
      Functor.congr_hom hxF φ
    have hy : (yF.map φ).base = eqToHom (hyObj u) ≫ lbl.map φ ≫ eqToHom (hyObj v).symm :=
      Functor.congr_hom hyF φ
    rw [hx, hy, Category.assoc, Category.assoc, eqToHom_trans,
      ← Category.assoc (eqToHom (hobj_base u).symm), eqToHom_trans]
  let homNT : xF ⟶ yF :=
    { app := fun u => ⟨eqToHom (hobj_base u), discreteCat_hom_of_eq ((hSub _).elim _ _)⟩
      naturality := fun {u v} φ =>
        Pseudofunctor.Grothendieck.Hom.ext _ _ (hbase_nat φ) (Discrete.hom_eq) }
  let invNT : yF ⟶ xF :=
    { app := fun u => ⟨eqToHom (hobj_base u).symm, discreteCat_hom_of_eq ((hSub _).elim _ _)⟩
      naturality := fun {u v} φ =>
        Pseudofunctor.Grothendieck.Hom.ext _ _ (hbase_nat_inv φ) (Discrete.hom_eq) }
  have hhom_lift : W.IsHomLift (𝟙 lbl) homNT :=
    IsHomLift.of_fac W (𝟙 lbl) homNT hxF hyF (by
      apply NatTrans.ext; funext u
      have hl : (eqToHom hxF.symm ≫ W.map homNT ≫ eqToHom hyF).app u =
          eqToHom (hxObj u).symm ≫ eqToHom (hobj_base u) ≫ eqToHom (hyObj u) := by
        simp only [NatTrans.comp_app, eqToHom_app]; rfl
      rw [hl, eqToHom_trans, eqToHom_trans, eqToHom_refl]
      rfl)
  have hinv_lift : W.IsHomLift (𝟙 lbl) invNT :=
    IsHomLift.of_fac W (𝟙 lbl) invNT hyF hxF (by
      apply NatTrans.ext; funext u
      have hl : (eqToHom hyF.symm ≫ W.map invNT ≫ eqToHom hxF).app u =
          eqToHom (hyObj u).symm ≫ eqToHom (hobj_base u).symm ≫ eqToHom (hxObj u) := by
        simp only [NatTrans.comp_app, eqToHom_app]; rfl
      rw [hl, eqToHom_trans, eqToHom_trans, eqToHom_refl]
      rfl)
  exact
    { hom := ⟨homNT, hhom_lift⟩
      inv := ⟨invNT, hinv_lift⟩
      hom_inv_id := by
        apply Functor.Fiber.hom_ext
        apply NatTrans.ext; funext u
        change (homNT ≫ invNT).app u = 𝟙 (xF.obj u)
        refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ (Discrete.hom_eq)
        change eqToHom (hobj_base u) ≫ eqToHom (hobj_base u).symm = 𝟙 (xF.obj u).base
        rw [eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        apply Functor.Fiber.hom_ext
        apply NatTrans.ext; funext u
        change (invNT ≫ homNT).app u = 𝟙 (yF.obj u)
        refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ (Discrete.hom_eq)
        change eqToHom (hobj_base u).symm ≫ eqToHom (hobj_base u) = 𝟙 (yF.obj u).base
        rw [eqToHom_trans, eqToHom_refl] }

/-- For the trivial action on `Point = Over.mk (𝟙 S)`, the forgetful map
`stackActionQuotientForget G X_pt A_pt : [Point/G] ⟶ BG` is a fibrewise equivalence. -/
theorem stackActionQuotientForget_point_isFiberwiseEquiv
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X_pt : FppfSliceStack S)
    (A_pt : CoherentGroupPresheafAction (yonedaGrp.obj G) X_pt.val)
    (hApt : A_pt.action =
      (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (stackActionQuotientForget G X_pt A_pt).left.IsFiberwiseEquiv := by
  have hFibUnique : ∀ (Q : Mod (Over S) G.X),
      Nonempty (CoherentEquivariantMaps G A_pt Q) ∧
      ∀ (x y : CoherentEquivariantMaps G A_pt Q), Nonempty (x ≅ y) ∧ Subsingleton (x ⟶ y) := by
    intro Q
    suffices hGen : ∀ (P_pt : LocallyDiscrete
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1})
        (h : P_pt = (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor'),
        let Fib := ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget P_pt)).Fiber
          (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))
        Nonempty Fib ∧ ∀ (x y : Fib), Nonempty (x ≅ y) ∧ Subsingleton (x ⟶ y) by
      exact hGen A_pt.action hApt
    rintro _ rfl
    exact subsingletonAction_coherentEquivariantMaps_unique G
      (schemeActionPoints G (Over.mk (𝟙 S)))
      (fun x => ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩)
      (fun x => Over.homMk x.base.unop.hom (Category.comp_id _)) Q
  let F_forget := Pseudofunctor.CoGrothendieck.forget
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A_pt).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have hF_equiv : F_forget.IsEquivalence := by
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro a b φ ψ hφψ
      apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hφψ
      exact (hFibUnique ((torsorTotalSpace G).obj a.base)).2 _ _ |>.2.elim _ _
    · intro a b g
      exact ⟨⟨g, ((hFibUnique ((torsorTotalSpace G).obj a.base)).2 a.fiber _).1.some.hom⟩, rfl⟩
    · intro q
      let fibObj := (hFibUnique ((torsorTotalSpace G).obj q)).1.some
      exact ⟨⟨q, fibObj⟩, ⟨Iso.refl q⟩⟩
  let P := stackActionQuotientSlicePresentation G X_pt A_pt
  let α := stackActionQuotientSliceForget G X_pt A_pt
  have hP := stackActionQuotient_isStack G X_pt A_pt P.1 P.2.val P.2.property
  have hG_BG : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) := by
    intro U
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let eMap : Pseudofunctor.CoGrothendieck.map α ≅ P.2.val.functor ⋙ F_forget :=
    strongTransOfFibredFunctorIso hG_BG (P.2.val.functor ⋙ F_forget) (eqToIso P.2.property)
  have hMap_equiv : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ eMap.symm
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ P.2.val.isEquivalence_functor hF_equiv)
  have hα_fib : ∀ U : Over S, (α.app ⟨op U⟩).toFunctor.IsEquivalence :=
    strongTrans_app_isEquiv_of_coGrothendieck_map_isEquiv hG_BG α hMap_equiv
  exact StackOver.ofSliceMap_isFiberwiseEquiv hP.1 hG_BG hP.2
    (private_decl% (quotientSlice_isStack G.X (Over.mk (𝟙 S)))) α hα_fib

private lemma catPullback_snd_isEquiv {C D E : Type*} [Category C] [Category D] [Category E]
    (qF : C ⥤ E) (cF : D ⥤ E) [qF.IsEquivalence] :
    (Limits.CategoricalPullback.π₂ qF cF).IsEquivalence := by
  let sndF : Limits.CategoricalPullback qF cF ⥤ D := Limits.CategoricalPullback.π₂ qF cF
  let invF : D ⥤ Limits.CategoricalPullback qF cF :=
    { obj := fun y =>
        ⟨qF.objPreimage (cF.obj y), y, qF.objObjPreimageIso (cF.obj y)⟩
      map := fun {y₁ y₂} g =>
        ⟨qF.preimage ((qF.objObjPreimageIso (cF.obj y₁)).hom ≫ cF.map g ≫
            (qF.objObjPreimageIso (cF.obj y₂)).inv),
         g, by simp⟩
      map_id := fun y => by
        apply Limits.CategoricalPullback.hom_ext
        · apply qF.map_injective; simp
        · rfl
      map_comp := fun g₁ g₂ => by
        apply Limits.CategoricalPullback.hom_ext
        · apply qF.map_injective; simp [Category.assoc]
        · rfl }
  let unitIso : 𝟭 (Limits.CategoricalPullback qF cF) ≅ sndF ⋙ invF :=
    NatIso.ofComponents
      (fun x =>
        let h_fst : x.fst ⟶ qF.objPreimage (cF.obj x.snd) :=
          qF.preimage (x.iso.hom ≫ (qF.objObjPreimageIso (cF.obj x.snd)).inv)
        let i_fst : qF.objPreimage (cF.obj x.snd) ⟶ x.fst :=
          qF.preimage ((qF.objObjPreimageIso (cF.obj x.snd)).hom ≫ x.iso.inv)
        { hom :=
            ⟨h_fst, 𝟙 x.snd, by
               change qF.map h_fst ≫ (qF.objObjPreimageIso (cF.obj x.snd)).hom =
                 x.iso.hom ≫ cF.map (𝟙 x.snd)
               rw [Functor.map_preimage, cF.map_id, Category.comp_id, Category.assoc,
                 Iso.inv_hom_id, Category.comp_id]⟩
          inv :=
            ⟨i_fst, 𝟙 x.snd, by
               change qF.map i_fst ≫ x.iso.hom =
                 (qF.objObjPreimageIso (cF.obj x.snd)).hom ≫ cF.map (𝟙 x.snd)
               rw [Functor.map_preimage, cF.map_id, Category.comp_id, Category.assoc,
                 Iso.inv_hom_id, Category.comp_id]⟩
          hom_inv_id := by
            apply Limits.CategoricalPullback.hom_ext
            · apply qF.map_injective
              change qF.map (h_fst ≫ i_fst) = qF.map (𝟙 x.fst)
              rw [qF.map_comp, qF.map_id, Functor.map_preimage, Functor.map_preimage,
                Category.assoc, ← Category.assoc (qF.objObjPreimageIso (cF.obj x.snd)).inv,
                Iso.inv_hom_id, Category.id_comp, Iso.hom_inv_id]
            · exact Category.comp_id (𝟙 x.snd)
          inv_hom_id := by
            apply Limits.CategoricalPullback.hom_ext
            · apply qF.map_injective
              change qF.map (i_fst ≫ h_fst) = qF.map (𝟙 (qF.objPreimage (cF.obj x.snd)))
              rw [qF.map_comp, qF.map_id, Functor.map_preimage, Functor.map_preimage,
                Category.assoc, ← Category.assoc x.iso.inv, Iso.inv_hom_id, Category.id_comp,
                Iso.hom_inv_id]
            · exact Category.comp_id (𝟙 x.snd) })
      (fun {x₁ x₂} φ => by
        apply Limits.CategoricalPullback.hom_ext
        · apply qF.map_injective
          let h₁ : x₁.fst ⟶ qF.objPreimage (cF.obj x₁.snd) :=
            qF.preimage (x₁.iso.hom ≫ (qF.objObjPreimageIso (cF.obj x₁.snd)).inv)
          let h₂ : x₂.fst ⟶ qF.objPreimage (cF.obj x₂.snd) :=
            qF.preimage (x₂.iso.hom ≫ (qF.objObjPreimageIso (cF.obj x₂.snd)).inv)
          let g₁₂ : qF.objPreimage (cF.obj x₁.snd) ⟶ qF.objPreimage (cF.obj x₂.snd) :=
            qF.preimage ((qF.objObjPreimageIso (cF.obj x₁.snd)).hom ≫ cF.map φ.snd ≫
              (qF.objObjPreimageIso (cF.obj x₂.snd)).inv)
          change qF.map (φ.fst ≫ h₂) = qF.map (h₁ ≫ g₁₂)
          rw [qF.map_comp, qF.map_comp, Functor.map_preimage, Functor.map_preimage,
            Functor.map_preimage]
          have hφ : qF.map φ.fst ≫ x₂.iso.hom = x₁.iso.hom ≫ cF.map φ.snd := φ.w
          rw [← Category.assoc, hφ, Category.assoc, Category.assoc,
            ← Category.assoc (qF.objObjPreimageIso (cF.obj x₁.snd)).inv,
            Iso.inv_hom_id, Category.id_comp]
        · exact (Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm)
  let counitIso : invF ⋙ sndF ≅ 𝟭 D := Iso.refl _
  exact (CategoryTheory.Equivalence.mk sndF invF unitIso counitIso).isEquivalence_functor

/-- The second projection of the 2-fibre product `M₀ = [Point/G] ×_{BG} B ⟶ B` is a fibrewise
equivalence. -/
theorem stackActionMixedQuotient_pointSnd_isFiberwiseEquiv
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X_pt : FppfSliceStack S)
    (A_pt : CoherentGroupPresheafAction (yonedaGrp.obj G) X_pt.val)
    (hApt : A_pt.action =
      (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    (StackOver.twoFibreProductSnd (stackActionQuotientForget G X_pt A_pt)
      (Classical.choose (torsor_classifyingMap_exists G.X B P))).left.IsFiberwiseEquiv := by
  have hQ := stackActionQuotientForget_point_isFiberwiseEquiv G X_pt A_pt hApt
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hQ ⊢
  intro U
  have := hQ U
  exact catPullback_snd_isEquiv _ _

end PointEquivalence

end HodgeAtoms.Stack
