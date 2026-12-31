module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_slice
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_slice.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private def discreteCat_iso_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ≅ b :=
  { hom := Discrete.eqToHom h
    inv := Discrete.eqToHom h.symm
    hom_inv_id := Discrete.hom_eq
    inv_hom_id := Discrete.hom_eq }

section QuotientOpenTorsorEquiv

private lemma fiberObj_base_eq {C : Type (u + 1)} [Category.{u, u + 1} C]
    {FQ FP : C ⥤ Type u}
    {F0 : Grothendieck (FQ ⋙ discreteCat.{u, u}) ⥤
      (FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck}
    (hF0 : ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).obj F0 =
      Grothendieck.forget (FQ ⋙ discreteCat.{u, u}))
    (v : Grothendieck (FQ ⋙ discreteCat.{u, u})) :
    (F0.obj v).base = v.base :=
  Functor.congr_obj hF0 v

private lemma fiberMap_base_eq {C : Type (u + 1)} [Category.{u, u + 1} C]
    {FQ FP : C ⥤ Type u}
    {F0 : Grothendieck (FQ ⋙ discreteCat.{u, u}) ⥤
      (FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck}
    (hF0 : ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).obj F0 =
      Grothendieck.forget (FQ ⋙ discreteCat.{u, u}))
    {v₁ v₂ : Grothendieck (FQ ⋙ discreteCat.{u, u})} (φ : v₁ ⟶ v₂) :
    (F0.map φ).base =
      eqToHom (fiberObj_base_eq hF0 v₁) ≫ φ.base ≫ eqToHom (fiberObj_base_eq hF0 v₂).symm :=
  Functor.congr_hom hF0 φ

/-- Extract a natural transformation `FQ ⟶ FP` from a functor between Grothendieck constructions
strictly over the base category `C`. -/
private def discreteFiberEval {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u)
    (F : ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
      (Grothendieck.forget (FQ ⋙ discreteCat.{u, u}))) :
    FQ ⟶ FP :=
  let Lbl := Grothendieck (FQ ⋙ discreteCat.{u, u})
  let AP := (FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let F0 : Lbl ⥤ AP.Grothendieck := F.1
  have hF0 : ((Functor.whiskeringRight Lbl _ _).obj
      (Pseudofunctor.Grothendieck.forget AP)).obj F0 =
      Grothendieck.forget (FQ ⋙ discreteCat.{u, u}) := F.2
  { app := fun c => TypeCat.ofHom fun x =>
      let v : Lbl := ⟨c, ULift.up (Discrete.mk x)⟩
      FP.map (eqToHom (fiberObj_base_eq hF0 v)) (F0.obj v).fiber.down.as
    naturality := fun {c₁ c₂} f => by
      ext x
      let v₁ : Lbl := ⟨c₁, ULift.up (Discrete.mk x)⟩
      let v₂ : Lbl := ⟨c₂, ULift.up (Discrete.mk (FQ.map f x))⟩
      let arrow : v₁ ⟶ v₂ := ⟨f, Discrete.eqToHom rfl⟩
      have hbase := fiberMap_base_eq hF0 arrow
      have hfib : FP.map (F0.map arrow).base (F0.obj v₁).fiber.down.as =
          (F0.obj v₂).fiber.down.as := Discrete.eq_of_hom (F0.map arrow).fiber
      have h1 := congrArg (FP.map (eqToHom (fiberObj_base_eq hF0 v₂))) hfib
      rw [hbase, ← Functor.map_comp_apply, Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, Functor.map_comp_apply] at h1
      exact h1.symm }

private def discreteFiberFwd {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u) :
    ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
      (Grothendieck.forget (FQ ⋙ discreteCat.{u, u})) ⥤
      Discrete (FQ ⟶ FP) :=
  let Lbl := Grothendieck (FQ ⋙ discreteCat.{u, u})
  let AP := (FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let lbl := Grothendieck.forget (FQ ⋙ discreteCat.{u, u})
  let W := (Functor.whiskeringRight Lbl AP.Grothendieck C).obj (Pseudofunctor.Grothendieck.forget AP)
  { obj := fun F => Discrete.mk (discreteFiberEval FQ FP F)
    map := fun {F₁ F₂} α => Discrete.eqToHom (by
      let F₁0 : Lbl ⥤ AP.Grothendieck := F₁.1
      let F₂0 : Lbl ⥤ AP.Grothendieck := F₂.1
      let α0 : F₁0 ⟶ F₂0 := α.1
      have hF₁ : W.obj F₁0 = lbl := F₁.2
      have hF₂ : W.obj F₂0 = lbl := F₂.2
      have : W.IsHomLift (𝟙 lbl) α0 := α.2
      ext c x
      let v : Lbl := ⟨c, ULift.up (Discrete.mk x)⟩
      have hfac := congrArg (fun τ => τ.app v) (IsHomLift.fac' W (𝟙 lbl) α0)
      simp only [NatTrans.comp_app, eqToHom_app] at hfac
      change (α0.app v).base =
        eqToHom (fiberObj_base_eq hF₁ v) ≫ 𝟙 v.base ≫
          eqToHom (fiberObj_base_eq hF₂ v).symm at hfac
      have hbase : (α0.app v).base =
          eqToHom (fiberObj_base_eq hF₁ v) ≫ eqToHom (fiberObj_base_eq hF₂ v).symm := by
        simpa only [Category.id_comp] using hfac
      have hfib : FP.map (α0.app v).base (F₁0.obj v).fiber.down.as =
          (F₂0.obj v).fiber.down.as := Discrete.eq_of_hom (α0.app v).fiber
      have h1 := congrArg (FP.map (eqToHom (fiberObj_base_eq hF₂ v))) hfib
      rw [hbase, ← Functor.map_comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] at h1
      exact h1)
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }

private def discreteFiberBwdObj {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u) (τ : FQ ⟶ FP) :
    ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
      (Grothendieck.forget (FQ ⋙ discreteCat.{u, u})) :=
  ⟨{ obj := fun v => ⟨v.base, ULift.up (Discrete.mk (τ.app v.base v.fiber.down.as))⟩
     map := fun {v₁ v₂} φ =>
       ⟨φ.base, Discrete.eqToHom (by
         have hφ : FQ.map φ.base v₁.fiber.down.as = v₂.fiber.down.as := Discrete.eq_of_hom φ.fiber
         change FP.map φ.base (τ.app v₁.base v₁.fiber.down.as) = τ.app v₂.base v₂.fiber.down.as
         have hnat := ConcreteCategory.congr_hom (τ.naturality φ.base) v₁.fiber.down.as
         exact hnat.symm.trans (congrArg (τ.app v₂.base) hφ))⟩
     map_id := fun _ => Pseudofunctor.Grothendieck.Hom.ext _ _ rfl Discrete.hom_eq
     map_comp := fun _ _ => Pseudofunctor.Grothendieck.Hom.ext _ _ rfl Discrete.hom_eq }, rfl⟩

private def discreteFiberBwd {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u) :
    Discrete (FQ ⟶ FP) ⥤
      ((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
        (Pseudofunctor.Grothendieck.forget
          ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
        (Grothendieck.forget (FQ ⋙ discreteCat.{u, u})) :=
  { obj := fun τ => discreteFiberBwdObj FQ FP τ.as
    map := fun {τ₁ τ₂} φ =>
      have h : τ₁ = τ₂ := by cases τ₁; cases τ₂; cases Discrete.eq_of_hom φ; rfl
      eqToHom (by subst h; rfl)
    map_id := fun _ => by simp
    map_comp := fun {τ₁ τ₂ τ₃} φ ψ => by
      cases τ₁; cases τ₂; cases τ₃
      cases Discrete.eq_of_hom φ; cases Discrete.eq_of_hom ψ
      simp }

private def discreteFiberUnit {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u) :
    𝟭 (((Functor.whiskeringRight (Grothendieck (FQ ⋙ discreteCat.{u, u})) _ _).obj
        (Pseudofunctor.Grothendieck.forget
          ((FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
        (Grothendieck.forget (FQ ⋙ discreteCat.{u, u}))) ≅
      discreteFiberFwd FQ FP ⋙ discreteFiberBwd FQ FP :=
  let Lbl := Grothendieck (FQ ⋙ discreteCat.{u, u})
  let AP := (FP ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let lbl := Grothendieck.forget (FQ ⋙ discreteCat.{u, u})
  let W := (Functor.whiskeringRight Lbl AP.Grothendieck C).obj (Pseudofunctor.Grothendieck.forget AP)
  NatIso.ofComponents
    (fun F =>
      let F0 : Lbl ⥤ AP.Grothendieck := F.1
      have hF0 : W.obj F0 = lbl := F.2
      let τF : FQ ⟶ FP := discreteFiberEval FQ FP F
      let B0 : Lbl ⥤ AP.Grothendieck := (discreteFiberBwdObj FQ FP τF).1
      have hB0 : W.obj B0 = lbl := rfl
      let homNT : F0 ⟶ B0 :=
        { app := fun v =>
            ⟨eqToHom (fiberObj_base_eq hF0 v), Discrete.eqToHom (by
              change FP.map (eqToHom (fiberObj_base_eq hF0 v)) (F0.obj v).fiber.down.as =
                τF.app v.base v.fiber.down.as
              rfl)⟩
          naturality := fun {v₁ v₂} φ => by
            refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
            have hF := fiberMap_base_eq hF0 φ
            change (F0.map φ).base ≫ eqToHom (fiberObj_base_eq hF0 v₂) =
              eqToHom (fiberObj_base_eq hF0 v₁) ≫ φ.base
            rw [hF, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
      let invNT : B0 ⟶ F0 :=
        { app := fun v =>
            ⟨eqToHom (fiberObj_base_eq hF0 v).symm, Discrete.eqToHom (by
              change FP.map (eqToHom (fiberObj_base_eq hF0 v).symm)
                  (FP.map (eqToHom (fiberObj_base_eq hF0 v)) (F0.obj v).fiber.down.as) =
                (F0.obj v).fiber.down.as
              rw [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl]
              exact ConcreteCategory.congr_hom (FP.map_id (F0.obj v).base) (F0.obj v).fiber.down.as)⟩
          naturality := fun {v₁ v₂} φ => by
            refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
            have hF := fiberMap_base_eq hF0 φ
            change φ.base ≫ eqToHom (fiberObj_base_eq hF0 v₂).symm =
              eqToHom (fiberObj_base_eq hF0 v₁).symm ≫ (F0.map φ).base
            rw [hF, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
      have hhom : W.IsHomLift (𝟙 lbl) homNT :=
        IsHomLift.of_fac W (𝟙 lbl) homNT hF0 hB0 (by
          apply NatTrans.ext; funext v
          have hl : (eqToHom hF0.symm ≫ W.map homNT ≫ eqToHom hB0).app v =
              eqToHom (fiberObj_base_eq hF0 v).symm ≫ eqToHom (fiberObj_base_eq hF0 v) ≫ eqToHom rfl := by
            simp only [NatTrans.comp_app, eqToHom_app]; rfl
          rw [hl, eqToHom_trans, eqToHom_trans, eqToHom_refl]; rfl)
      have hinv : W.IsHomLift (𝟙 lbl) invNT :=
        IsHomLift.of_fac W (𝟙 lbl) invNT hB0 hF0 (by
          apply NatTrans.ext; funext v
          have hl : (eqToHom hB0.symm ≫ W.map invNT ≫ eqToHom hF0).app v =
              eqToHom rfl ≫ eqToHom (fiberObj_base_eq hF0 v).symm ≫ eqToHom (fiberObj_base_eq hF0 v) := by
            simp only [NatTrans.comp_app, eqToHom_app]; rfl
          rw [hl, eqToHom_trans, eqToHom_trans, eqToHom_refl]; rfl)
      { hom := ⟨homNT, hhom⟩
        inv := ⟨invNT, hinv⟩
        hom_inv_id := by
          apply Functor.Fiber.hom_ext; apply NatTrans.ext; funext v
          change (homNT ≫ invNT).app v = 𝟙 (F0.obj v)
          refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
          change eqToHom (fiberObj_base_eq hF0 v) ≫ eqToHom (fiberObj_base_eq hF0 v).symm =
            𝟙 (F0.obj v).base
          rw [eqToHom_trans, eqToHom_refl]
        inv_hom_id := by
          apply Functor.Fiber.hom_ext; apply NatTrans.ext; funext v
          change (invNT ≫ homNT).app v = 𝟙 (B0.obj v)
          refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
          change eqToHom (fiberObj_base_eq hF0 v).symm ≫ eqToHom (fiberObj_base_eq hF0 v) =
            𝟙 (B0.obj v).base
          rw [eqToHom_trans, eqToHom_refl]; rfl })
    (fun {F₁ F₂} α => by
      let F₁0 : Lbl ⥤ AP.Grothendieck := F₁.1
      let F₂0 : Lbl ⥤ AP.Grothendieck := F₂.1
      let α0 : F₁0 ⟶ F₂0 := α.1
      have : W.IsHomLift (𝟙 lbl) α0 := α.2
      apply Functor.Fiber.hom_ext; apply NatTrans.ext; funext v
      have hα := congrArg (fun τ => τ.app v) (IsHomLift.commSq W (𝟙 lbl) α0).w
      simp only [NatTrans.comp_app, eqToHom_app] at hα
      refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      have hbase_r : ∀ {τ₁ τ₂ : Discrete (FQ ⟶ FP)} (φ : τ₁ ⟶ τ₂),
          (((discreteFiberBwd FQ FP).map φ).1.app v).base = 𝟙 (lbl.obj v) := by
        intro τ₁ τ₂ φ; cases τ₁; cases τ₂; cases Discrete.eq_of_hom φ; rfl
      change (α0.app v).base ≫ eqToHom (fiberObj_base_eq F₂.2 v) =
        eqToHom (fiberObj_base_eq F₁.2 v) ≫
          (((discreteFiberBwd FQ FP).map ((discreteFiberFwd FQ FP).map α)).1.app v).base
      rw [hbase_r]
      exact hα)

private def discreteFiberCounit {C : Type (u + 1)} [Category.{u, u + 1} C]
    (FQ FP : C ⥤ Type u) :
    discreteFiberBwd FQ FP ⋙ discreteFiberFwd FQ FP ≅ 𝟭 (Discrete (FQ ⟶ FP)) :=
  NatIso.ofComponents
    (fun τ => Discrete.eqToIso (by
      ext c x
      change FP.map (eqToHom (rfl : c = c)) (τ.as.app c x) = τ.as.app c x
      rw [eqToHom_refl]
      exact ConcreteCategory.congr_hom (FP.map_id c) (τ.as.app c x)))
    (fun _ => Subsingleton.elim _ _)

/-- Pure Yoneda bijection: natural transformations `schemeActionPoints G Q.X ⟶ schemeActionPoints G P`
correspond bijectively to `G`-equivariant morphisms `Q ⟶ P` in `Mod (Over S) G.X`. -/
private def schemeActionPointsEquiv {S : Scheme.{u}} (G : Grp (Over S))
    (P : Over S) [ModObj G.X P] (Q : Mod (Over S) G.X) :
    (schemeActionPoints G Q.X ⟶ schemeActionPoints G P) ≃
      (Q ⟶ { X := P, mod := inferInstance }) :=
  let _ : ModObj G.X Q.X := Q.mod
  let baseQ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
    ⟨op Q.X, SingleObj.star (Q.X ⟶ G.X)⟩
  { toFun := fun τ =>
      let f : Q.X ⟶ P := τ.app baseQ (𝟙 Q.X)
      have h_at : ∀ (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
          (x : c.base.unop ⟶ Q.X), τ.app c x = x ≫ f := fun c x => by
        let bhom : baseQ ⟶ c := ⟨x.op, (1 : c.base.unop ⟶ G.X)⟩
        have hnat := ConcreteCategory.congr_hom (τ.naturality bhom) (𝟙 Q.X)
        change τ.app c ((1 : c.base.unop ⟶ G.X) • (x ≫ 𝟙 Q.X)) =
          (1 : c.base.unop ⟶ G.X) • (x ≫ f) at hnat
        simpa only [Category.comp_id, one_smul] using hnat
      { hom := f
        isModHom := ⟨by
          let baseGQ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
            ⟨op (G.X ⊗ Q.X), SingleObj.star (G.X ⊗ Q.X ⟶ G.X)⟩
          let bhom : baseQ ⟶ baseGQ := ⟨(snd G.X Q.X).op, (fst G.X Q.X : G.X ⊗ Q.X ⟶ G.X)⟩
          have hnat := ConcreteCategory.congr_hom (τ.naturality bhom) (𝟙 Q.X)
          have hact : ((schemeActionPoints G Q.X).map bhom) (𝟙 Q.X) = γ[G.X, Q.X] := by
            change lift (fst G.X Q.X) (snd G.X Q.X ≫ 𝟙 Q.X) ≫ γ[G.X, Q.X] = γ[G.X, Q.X]
            rw [Category.comp_id, lift_fst_snd, Category.id_comp]
          have hL : τ.app baseGQ (((schemeActionPoints G Q.X).map bhom) (𝟙 Q.X)) =
              γ[G.X, Q.X] ≫ f := by
            rw [hact]; exact h_at baseGQ γ[G.X, Q.X]
          have hR : ((schemeActionPoints G P).map bhom) f = (G.X ◁ f) ≫ γ[G.X, P] := by
            change lift (fst G.X Q.X) (snd G.X Q.X ≫ f) ≫ γ[G.X, P] = (G.X ◁ f) ≫ γ[G.X, P]
            rfl
          exact hL.symm.trans (hnat.trans hR)⟩ }
    invFun := fun u =>
      { app := fun _ => TypeCat.ofHom fun x => x ≫ u.hom
        naturality := fun {c₁ c₂} f => by
          ext x
          let g : c₂.base.unop ⟶ G.X := f.fiber
          let x' : c₁.base.unop ⟶ Q.X := x
          change (g • (f.base.unop ≫ x')) ≫ u.hom = g • (f.base.unop ≫ (x' ≫ u.hom))
          have := u.isModHom
          rw [← Category.assoc, IsModHom.map_smul] }
    left_inv := fun τ => by
      ext c x
      let x' : c.base.unop ⟶ Q.X := x
      let bhom : baseQ ⟶ c := ⟨x'.op, (1 : c.base.unop ⟶ G.X)⟩
      have hnat := ConcreteCategory.congr_hom (τ.naturality bhom) (𝟙 Q.X)
      change τ.app c ((1 : c.base.unop ⟶ G.X) • (x' ≫ 𝟙 Q.X)) =
        (1 : c.base.unop ⟶ G.X) • (x' ≫ τ.app baseQ (𝟙 Q.X)) at hnat
      rw [Category.comp_id, one_smul, one_smul] at hnat
      exact hnat.symm
    right_inv := fun u => by
      apply Mod.Hom.ext
      exact Category.id_comp u.hom }

private def coherentMaps_raw_equiv {S : Scheme.{u}} (G : Grp (Over S))
    (P : Over S) [ModObj G.X P] (Q : Mod (Over S) G.X) :
    ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})) ≌
    Discrete (Q ⟶ { X := P, mod := inferInstance }) :=
  let _ : ModObj G.X Q.X := Q.mod
  (CategoryTheory.Equivalence.mk
    (discreteFiberFwd (schemeActionPoints G Q.X) (schemeActionPoints G P))
    (discreteFiberBwd (schemeActionPoints G Q.X) (schemeActionPoints G P))
    (discreteFiberUnit (schemeActionPoints G Q.X) (schemeActionPoints G P))
    (discreteFiberCounit (schemeActionPoints G Q.X) (schemeActionPoints G P))).trans
    (Discrete.equivalence (schemeActionPointsEquiv G P Q))

/-- For a scheme `P : Over S` with a `G`-action and its action `A_P`, the category of coherent
equivariant maps `CoherentEquivariantMaps G A_P Q` is equivalent to the discrete category of
`G`-equivariant morphisms `Q ⟶ { X := P }` in `Mod (Over S) G.X`. -/
def coherentEquivariantMaps_scheme_equiv {S : Scheme.{u}} (G : Grp (Over S))
    {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (P : Over S) [ModObj G.X P]
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
    (hAP : A_P.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (Q : Mod (Over S) G.X) :
    CoherentEquivariantMaps G A_P Q ≌ Discrete (Q ⟶ { X := P, mod := inferInstance }) :=
  (show ∀ (AP : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1}),
      AP = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' →
      (((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
        (Pseudofunctor.Grothendieck.forget AP)).Fiber
        (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})) ≌
      Discrete (Q ⟶ { X := P, mod := inferInstance })) from
    fun _ h => by cases h; exact coherentMaps_raw_equiv G P Q) A_P.action hAP

private lemma coherentMaps_raw_precomp {S : Scheme.{u}} (G : Grp (Over S))
    (P : Over S) [ModObj G.X P] {Q₁ Q₂ : Mod (Over S) G.X} (a : Q₁ ⟶ Q₂)
    (u₀ : Q₂ ⟶ { X := P, mod := inferInstance }) :
    let AP := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let A' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ := { action := AP, restrict := rfl }
    ((coherentMaps_raw_equiv G P Q₁).functor.obj
      ((coherentEquivariantMapsPrecomp G A' a).obj
        ((coherentMaps_raw_equiv G P Q₂).inverse.obj (Discrete.mk u₀)))).as =
      a ≫ u₀ := by
  let _ : ModObj G.X Q₁.X := Q₁.mod
  let _ : ModObj G.X Q₂.X := Q₂.mod
  apply Mod.Hom.ext
  let baseQ₁ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
    ⟨op Q₁.X, SingleObj.star (Q₁.X ⟶ G.X)⟩
  change ((schemeActionPoints G P).map (eqToHom (rfl : baseQ₁ = baseQ₁)))
    ((𝟙 Q₁.X ≫ a.hom) ≫ u₀.hom) = a.hom ≫ u₀.hom
  rw [eqToHom_refl, Category.id_comp]
  exact congrArg (fun φ : (schemeActionPoints G P).obj baseQ₁ ⟶ (schemeActionPoints G P).obj baseQ₁ =>
    φ (a.hom ≫ u₀.hom)) ((schemeActionPoints G P).map_id baseQ₁)

/-- Naturality of `coherentEquivariantMaps_scheme_equiv.functor` under precomposition `a : Q₁ ⟶ Q₂`. -/
lemma coherentEquivariantMaps_scheme_equiv_precomp {S : Scheme.{u}} (G : Grp (Over S))
    {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (P : Over S) [ModObj G.X P]
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
    (hAP : A_P.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q₁ Q₂ : Mod (Over S) G.X} (a : Q₁ ⟶ Q₂)
    (F : CoherentEquivariantMaps G A_P Q₂) :
    ((coherentEquivariantMaps_scheme_equiv G P A_P hAP Q₁).functor.obj
      ((coherentEquivariantMapsPrecomp G A_P a).obj F)).as =
    a ≫ ((coherentEquivariantMaps_scheme_equiv G P A_P hAP Q₂).functor.obj F).as := by
  let e₂ := coherentEquivariantMaps_scheme_equiv G P A_P hAP Q₂
  let e₁ := coherentEquivariantMaps_scheme_equiv G P A_P hAP Q₁
  let u : Q₂ ⟶ { X := P, mod := inferInstance } := (e₂.functor.obj F).as
  have hF_iso : F ≅ e₂.inverse.obj (Discrete.mk u) := e₂.unitIso.app F
  have hpre_eq : (e₁.functor.obj ((coherentEquivariantMapsPrecomp G A_P a).obj F)).as =
      (e₁.functor.obj ((coherentEquivariantMapsPrecomp G A_P a).obj (e₂.inverse.obj (Discrete.mk u)))).as :=
    Discrete.eq_of_hom (e₁.functor.map ((coherentEquivariantMapsPrecomp G A_P a).map hF_iso.hom))
  rw [hpre_eq]
  suffices hGen : ∀ (AP : LocallyDiscrete
      (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1})
      (h : AP = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (u₀ : Q₂ ⟶ { X := P, mod := inferInstance }),
      let A' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ :=
        { action := AP, restrict := rfl }
      ((coherentEquivariantMaps_scheme_equiv G P A' h Q₁).functor.obj
        ((coherentEquivariantMapsPrecomp G A' a).obj
          ((coherentEquivariantMaps_scheme_equiv G P A' h Q₂).inverse.obj (Discrete.mk u₀)))).as =
        a ≫ u₀ by
    exact hGen A_P.action hAP u
  rintro _ rfl u₀
  exact coherentMaps_raw_precomp G P a u₀

private lemma coherentMaps_raw_postcomp {S : Scheme.{u}} (G : Grp (Over S))
    (P₁ P₂ : Over S) [ModObj G.X P₁] [ModObj G.X P₂]
    (eps : P₁ ⟶ P₂) [IsModHom G.X eps] (Q : Mod (Over S) G.X)
    (u₀ : Q ⟶ { X := P₁, mod := inferInstance }) :
    let AP₁ := (schemeActionPoints G P₁ ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let AP₂ := (schemeActionPoints G P₂ ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let A₁' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ := { action := AP₁, restrict := rfl }
    let A₂' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ := { action := AP₂, restrict := rfl }
    let f₀ : A₁'.action ⟶ A₂'.action := eqToHom rfl ≫ schemeActionMapStrongTrans G eps ≫ eqToHom rfl
    ((coherentEquivariantMaps_scheme_equiv G P₂ A₂' rfl Q).functor.obj
      ((coherentEquivariantMapsPostcomp G f₀ Q).obj
        ((coherentEquivariantMaps_scheme_equiv G P₁ A₁' rfl Q).inverse.obj (Discrete.mk u₀)))).as =
      u₀ ≫ ({ hom := eps, isModHom := inferInstance } :
        ({ X := P₁, mod := inferInstance } : Mod (Over S) G.X) ⟶
        { X := P₂, mod := inferInstance }) := by
  let _ : ModObj G.X Q.X := Q.mod
  apply Mod.Hom.ext
  dsimp only [coherentEquivariantMaps_scheme_equiv]
  let baseQ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
    ⟨op Q.X, SingleObj.star (Q.X ⟶ G.X)⟩
  have hApp : ((eqToHom (rfl : (schemeActionPoints G P₁ ⋙ discreteCat.{u, u + 1}).toPseudofunctor' = _) ≫
      schemeActionMapStrongTrans G eps ≫
      eqToHom (rfl : (schemeActionPoints G P₂ ⋙ discreteCat.{u, u + 1}).toPseudofunctor' = _)).app
        ⟨baseQ⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Q.X ≫ u₀.hom))) =
      ULift.up (Discrete.mk ((𝟙 Q.X ≫ u₀.hom) ≫ eps)) := by
    rw [eqToHom_refl]
    exact schemeActionMapStrongTrans_app_obj G eps baseQ (𝟙 Q.X ≫ u₀.hom)
  change ((schemeActionPoints G P₂).map (eqToHom (rfl : baseQ = baseQ)))
    ((((eqToHom rfl ≫ schemeActionMapStrongTrans G eps ≫ eqToHom rfl).app ⟨baseQ⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 Q.X ≫ u₀.hom)))).down.as) = u₀.hom ≫ eps
  rw [hApp, eqToHom_refl, Category.id_comp]
  exact congrArg (fun φ : (schemeActionPoints G P₂).obj baseQ ⟶ (schemeActionPoints G P₂).obj baseQ =>
    φ (u₀.hom ≫ eps)) ((schemeActionPoints G P₂).map_id baseQ)

/-- Naturality of `coherentEquivariantMaps_scheme_equiv.functor` under equivariant
postcomposition `eps : P₁ ⟶ P₂`. -/
lemma coherentEquivariantMaps_scheme_equiv_postcomp {S : Scheme.{u}} (G : Grp (Over S))
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (P₁ P₂ : Over S) [ModObj G.X P₁] [ModObj G.X P₂]
    (eps : P₁ ⟶ P₂) [IsModHom G.X eps]
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂)
    (hA₁ : A₁.action = (schemeActionPoints G P₁ ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hA₂ : A₂.action = (schemeActionPoints G P₂ ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : A₁.action ⟶ A₂.action)
    (hf : f = eqToHom hA₁ ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hA₂.symm)
    (Q : Mod (Over S) G.X)
    (F : CoherentEquivariantMaps G A₁ Q) :
    ((coherentEquivariantMaps_scheme_equiv G P₂ A₂ hA₂ Q).functor.obj
      ((coherentEquivariantMapsPostcomp G f Q).obj F)).as =
    ((coherentEquivariantMaps_scheme_equiv G P₁ A₁ hA₁ Q).functor.obj F).as ≫
      ({ hom := eps, isModHom := inferInstance } :
        ({ X := P₁, mod := inferInstance } : Mod (Over S) G.X) ⟶
        { X := P₂, mod := inferInstance }) := by
  let e₁ := coherentEquivariantMaps_scheme_equiv G P₁ A₁ hA₁ Q
  let e₂ := coherentEquivariantMaps_scheme_equiv G P₂ A₂ hA₂ Q
  let u : Q ⟶ { X := P₁, mod := inferInstance } := (e₁.functor.obj F).as
  have hF_iso : F ≅ e₁.inverse.obj (Discrete.mk u) := e₁.unitIso.app F
  have hpost_eq : (e₂.functor.obj ((coherentEquivariantMapsPostcomp G f Q).obj F)).as =
      (e₂.functor.obj ((coherentEquivariantMapsPostcomp G f Q).obj
        (e₁.inverse.obj (Discrete.mk u)))).as :=
    Discrete.eq_of_hom (e₂.functor.map ((coherentEquivariantMapsPostcomp G f Q).map hF_iso.hom))
  rw [hpost_eq]
  suffices hGen : ∀ (AP₁ AP₂ : LocallyDiscrete
      (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1})
      (h₁ : AP₁ = (schemeActionPoints G P₁ ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (h₂ : AP₂ = (schemeActionPoints G P₂ ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (f₀ : AP₁ ⟶ AP₂)
      (_hf₀ : f₀ = eqToHom h₁ ≫ schemeActionMapStrongTrans G eps ≫ eqToHom h₂.symm)
      (u₀ : Q ⟶ { X := P₁, mod := inferInstance }),
      let A₁' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ := { action := AP₁, restrict := rfl }
      let A₂' : CoherentGroupPresheafAction (yonedaGrp.obj G) _ := { action := AP₂, restrict := rfl }
      ((coherentEquivariantMaps_scheme_equiv G P₂ A₂' h₂ Q).functor.obj
        ((coherentEquivariantMapsPostcomp G f₀ Q).obj
          ((coherentEquivariantMaps_scheme_equiv G P₁ A₁' h₁ Q).inverse.obj (Discrete.mk u₀)))).as =
        u₀ ≫ ({ hom := eps, isModHom := inferInstance } :
          ({ X := P₁, mod := inferInstance } : Mod (Over S) G.X) ⟶
          { X := P₂, mod := inferInstance }) by
    exact hGen A₁.action A₂.action hA₁ hA₂ f hf u
  rintro _ _ rfl rfl _ rfl u₀
  exact coherentMaps_raw_postcomp G P₁ P₂ eps Q u₀

private def quotientStack_openTorsor_pbBaseMap
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck}
    (φ : x ⟶ y) :
    (⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩ :
        (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶
      ⟨y.base, QuotientStack.pullbackObj y.fiber.down.as P_pt⟩ := by
  let _ : ModObj G.X P_pt.E := P_pt.act
  let _ : IsFppfGTorsor (G := G.X) P_pt.π := P_pt.isTorsor
  let f : x.base ⟶ y.base := φ.base
  let gx : x.base ⟶ B := x.fiber.down.as
  let gy : y.base ⟶ B := y.fiber.down.as
  have hfac : f ≫ gy = gx := (Discrete.eq_of_hom φ.fiber).symm
  exact ⟨f, eqToHom (congrArg (fun t => QuotientStack.pullbackObj t P_pt) hfac.symm) ≫
    QuotientStack.pullbackCompHom f gy P_pt⟩

private lemma quotientStack_openTorsor_pbBaseMap_tot
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck}
    (φ : x ⟶ y) :
    (torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt φ) ≫
      ({ hom := pullback.fst P_pt.π y.fiber.down.as
         isModHom := torsorPullbackFst_isModHom G P_pt y.fiber.down.as } :
        (torsorTotalSpace G).obj ⟨y.base, QuotientStack.pullbackObj y.fiber.down.as P_pt⟩ ⟶
          { X := P_pt.E, mod := P_pt.act }) =
      { hom := pullback.fst P_pt.π x.fiber.down.as
        isModHom := torsorPullbackFst_isModHom G P_pt x.fiber.down.as } := by
  apply Mod.Hom.ext
  have hfac : φ.base ≫ y.fiber.down.as = x.fiber.down.as :=
    (Discrete.eq_of_hom φ.fiber).symm
  have key : ∀ (t : x.base ⟶ B) (h : t = φ.base ≫ y.fiber.down.as),
      (eqToHom (congrArg (fun s => QuotientStack.pullbackObj s P_pt) h) ≫
        QuotientStack.pullbackCompHom φ.base y.fiber.down.as P_pt).u ≫
        pullback.fst (pullback.snd P_pt.π y.fiber.down.as) φ.base ≫
        pullback.fst P_pt.π y.fiber.down.as =
      pullback.fst P_pt.π t := by
    intro t h
    cases h
    rw [show congrArg (fun s => QuotientStack.pullbackObj s P_pt)
        (rfl : φ.base ≫ y.fiber.down.as = φ.base ≫ y.fiber.down.as) = rfl from rfl,
      eqToHom_refl, Category.id_comp]
    exact pullbackLeftPullbackSndIso_inv_fst P_pt.π y.fiber.down.as φ.base
  exact key _ hfac.symm

private lemma quotientStack_openTorsor_pbBaseMap_id
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck) :
    quotientStack_openTorsor_pbBaseMap G B P_pt (𝟙 x) =
      𝟙 (⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩ :
        (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) := by
  let mapB : x.base ⟶ B := x.fiber.down.as
  let pbObjX : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    ⟨x.base, QuotientStack.pullbackObj mapB P_pt⟩
  let idObj : pbObjX ⟶ pbObjX := 𝟙 pbObjX
  refine Pseudofunctor.CoGrothendieck.Hom.ext (quotientStack_openTorsor_pbBaseMap G B P_pt (𝟙 x)) idObj rfl ?_
  apply QuotientStackHom.ext
  let u₁ : pullback P_pt.π mapB ⟶ pullback (pullback.snd P_pt.π mapB) (𝟙 x.base) :=
    (quotientStack_openTorsor_pbBaseMap G B P_pt (𝟙 x)).fiber.u
  let u₂ : pullback P_pt.π mapB ⟶ pullback (pullback.snd P_pt.π mapB) (𝟙 x.base) :=
    idObj.fiber.u
  have hu₁_over : u₁ ≫ pullback.snd (pullback.snd P_pt.π mapB) (𝟙 x.base) =
      pullback.snd P_pt.π mapB := (quotientStack_openTorsor_pbBaseMap G B P_pt (𝟙 x)).fiber.overT
  have hu₂_over : u₂ ≫ pullback.snd (pullback.snd P_pt.π mapB) (𝟙 x.base) =
      pullback.snd P_pt.π mapB := idObj.fiber.overT
  change u₁ = u₂
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hL : u₁ ≫ pullback.fst (pullback.snd P_pt.π mapB) (𝟙 x.base) ≫
          pullback.fst P_pt.π mapB = pullback.fst P_pt.π mapB :=
        congrArg Mod.Hom.hom (quotientStack_openTorsor_pbBaseMap_tot G B P_pt (𝟙 x))
      have hR : u₂ ≫ pullback.fst (pullback.snd P_pt.π mapB) (𝟙 x.base) ≫
          pullback.fst P_pt.π mapB = pullback.fst P_pt.π mapB := by
        have hid := congrArg (fun m => m.hom ≫ pullback.fst P_pt.π mapB)
          ((torsorTotalSpace G).map_id pbObjX)
        change (u₂ ≫ pullback.fst (pullback.snd P_pt.π mapB) (𝟙 x.base)) ≫
            pullback.fst P_pt.π mapB = 𝟙 _ ≫ pullback.fst P_pt.π mapB at hid
        rw [Category.assoc, Category.id_comp] at hid
        exact hid
      rw [Category.assoc, hL, Category.assoc, hR]
    · have hs : pullback.fst (pullback.snd P_pt.π mapB) (𝟙 x.base) ≫
          pullback.snd P_pt.π mapB =
          pullback.snd (pullback.snd P_pt.π mapB) (𝟙 x.base) ≫ 𝟙 x.base :=
        pullback.condition
      rw [Category.assoc, hs, Category.comp_id, Category.assoc, hs, Category.comp_id]
      exact hu₁_over.trans hu₂_over.symm
  · exact hu₁_over.trans hu₂_over.symm

private lemma quotientStack_openTorsor_pbBaseMap_comp
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    {x y z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    quotientStack_openTorsor_pbBaseMap G B P_pt (φ ≫ ψ) =
      quotientStack_openTorsor_pbBaseMap G B P_pt φ ≫
        quotientStack_openTorsor_pbBaseMap G B P_pt ψ := by
  let m₁ := quotientStack_openTorsor_pbBaseMap G B P_pt (φ ≫ ψ)
  let m₂ := quotientStack_openTorsor_pbBaseMap G B P_pt φ ≫
    quotientStack_openTorsor_pbBaseMap G B P_pt ψ
  refine Pseudofunctor.CoGrothendieck.Hom.ext m₁ m₂ rfl ?_
  apply QuotientStackHom.ext
  let u₁ : pullback P_pt.π x.fiber.down.as ⟶
      pullback (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) := m₁.fiber.u
  let u₂ : pullback P_pt.π x.fiber.down.as ⟶
      pullback (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) := m₂.fiber.u
  have hu₁_over : u₁ ≫ pullback.snd (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) =
      pullback.snd P_pt.π x.fiber.down.as := m₁.fiber.overT
  have hu₂_over : u₂ ≫ pullback.snd (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) =
      pullback.snd P_pt.π x.fiber.down.as := m₂.fiber.overT
  change u₁ = u₂
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hL : (u₁ ≫ pullback.fst (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base)) ≫
          pullback.fst P_pt.π z.fiber.down.as = pullback.fst P_pt.π x.fiber.down.as :=
        congrArg Mod.Hom.hom (quotientStack_openTorsor_pbBaseMap_tot G B P_pt (φ ≫ ψ))
      let f₁ : pullback P_pt.π x.fiber.down.as ⟶ pullback P_pt.π y.fiber.down.as :=
        ((torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt φ)).hom
      let f₂ : pullback P_pt.π y.fiber.down.as ⟶ pullback P_pt.π z.fiber.down.as :=
        ((torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt ψ)).hom
      have hR1 : f₁ ≫ pullback.fst P_pt.π y.fiber.down.as = pullback.fst P_pt.π x.fiber.down.as :=
        congrArg Mod.Hom.hom (quotientStack_openTorsor_pbBaseMap_tot G B P_pt φ)
      have hR2 : f₂ ≫ pullback.fst P_pt.π z.fiber.down.as = pullback.fst P_pt.π y.fiber.down.as :=
        congrArg Mod.Hom.hom (quotientStack_openTorsor_pbBaseMap_tot G B P_pt ψ)
      have hmc : u₂ ≫ pullback.fst (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) =
          f₁ ≫ f₂ :=
        congrArg Mod.Hom.hom ((torsorTotalSpace G).map_comp
          (quotientStack_openTorsor_pbBaseMap G B P_pt φ)
          (quotientStack_openTorsor_pbBaseMap G B P_pt ψ))
      have hR : (u₂ ≫ pullback.fst (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base)) ≫
          pullback.fst P_pt.π z.fiber.down.as = pullback.fst P_pt.π x.fiber.down.as := by
        rw [hmc, Category.assoc, hR2, hR1]
      exact hL.trans hR.symm
    · have hs : pullback.fst (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) ≫
          pullback.snd P_pt.π z.fiber.down.as =
          pullback.snd (pullback.snd P_pt.π z.fiber.down.as) (φ.base ≫ ψ.base) ≫
            (φ.base ≫ ψ.base) := pullback.condition
      rw [Category.assoc, hs, Category.assoc, hs, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ φ.base ≫ ψ.base) (hu₁_over.trans hu₂_over.symm)
  · exact hu₁_over.trans hu₂_over.symm

private lemma coherentEquivariantMaps_hom_subsingleton
    {S : Scheme.{u}} (G : Grp (Over S))
    {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (P : Over S) [ModObj G.X P]
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
    (hAP : A_P.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (Q : Mod (Over S) G.X)
    {a b : CoherentEquivariantMaps G A_P Q} (u v : a ⟶ b) : u = v := by
  apply (coherentEquivariantMaps_scheme_equiv G P A_P hAP Q).fullyFaithfulFunctor.map_injective
  exact Subsingleton.elim _ _

private lemma stackActionQuotientTotal_hom_ext
    {S : Scheme.{u}} (G : Grp (Over S))
    {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (P : Over S) [ModObj G.X P]
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
    (hAP : A_P.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {a b : StackActionQuotientTotal G A_P} (f g : a ⟶ b) (hbase : f.base = g.base) :
    f = g :=
  Pseudofunctor.CoGrothendieck.Hom.ext f g hbase
    (coherentEquivariantMaps_hom_subsingleton G P A_P hAP _ _ _)

private def quotientStack_openTorsor_pbFstMod
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck) :
    (torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩ ⟶
      { X := P_pt.E, mod := P_pt.act } :=
  { hom := pullback.fst P_pt.π x.fiber.down.as
    isModHom := torsorPullbackFst_isModHom G P_pt x.fiber.down.as }

private lemma quotientStack_openTorsor_G_tot_map_eq
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck}
    (φ : x ⟶ y) :
    (@coherentEquivariantMaps_scheme_equiv S G _ P_pt.E P_pt.act A_U hAU
      ((torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩) |>.functor.obj
      ((@coherentEquivariantMaps_scheme_equiv S G _ P_pt.E P_pt.act A_U hAU
        ((torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩)).inverse.obj
        (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt x)))).as =
    (@coherentEquivariantMaps_scheme_equiv S G _ P_pt.E P_pt.act A_U hAU
      ((torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩) |>.functor.obj
      ((coherentEquivariantMapsPrecomp G A_U
        ((torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt φ))).obj
        ((@coherentEquivariantMaps_scheme_equiv S G _ P_pt.E P_pt.act A_U hAU
          ((torsorTotalSpace G).obj ⟨y.base, QuotientStack.pullbackObj y.fiber.down.as P_pt⟩)).inverse.obj
          (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt y))))).as := by
  let _ : ModObj G.X P_pt.E := P_pt.act
  let eqv := fun Q => coherentEquivariantMaps_scheme_equiv G P_pt.E A_U hAU Q
  let pbObj : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck →
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    fun z => ⟨z.base, QuotientStack.pullbackObj z.fiber.down.as P_pt⟩
  have hpre := coherentEquivariantMaps_scheme_equiv_precomp G P_pt.E A_U hAU
    ((torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt φ))
    ((eqv ((torsorTotalSpace G).obj (pbObj y))).inverse.obj
      (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt y)))
  have hc1 : ((eqv ((torsorTotalSpace G).obj (pbObj x))).functor.obj
      ((eqv ((torsorTotalSpace G).obj (pbObj x))).inverse.obj
        (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt x)))).as =
      quotientStack_openTorsor_pbFstMod G B P_pt x :=
    Discrete.eq_of_hom ((eqv ((torsorTotalSpace G).obj (pbObj x))).counitIso.hom.app
      (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt x)))
  have hc2 : ((eqv ((torsorTotalSpace G).obj (pbObj y))).functor.obj
      ((eqv ((torsorTotalSpace G).obj (pbObj y))).inverse.obj
        (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt y)))).as =
      quotientStack_openTorsor_pbFstMod G B P_pt y :=
    Discrete.eq_of_hom ((eqv ((torsorTotalSpace G).obj (pbObj y))).counitIso.hom.app
      (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt y)))
  exact hc1.trans ((quotientStack_openTorsor_pbBaseMap_tot G B P_pt φ).symm.trans
    ((congrArg (((torsorTotalSpace G).map (quotientStack_openTorsor_pbBaseMap G B P_pt φ)) ≫ ·)
      hc2.symm).trans hpre.symm))

private def mkFunctorToCoGrothendieck {C B : Type*} [Category C] [Category B]
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat)
    (hsub : ∀ {b : B} {x y : F.obj ⟨op b⟩} (u v : x ⟶ y), u = v)
    (objB : C → B)
    (objF : ∀ c : C, F.obj ⟨op (objB c)⟩)
    (mapB : ∀ {c₁ c₂ : C}, (c₁ ⟶ c₂) → (objB c₁ ⟶ objB c₂))
    (mapF : ∀ {c₁ c₂ : C} (φ : c₁ ⟶ c₂), objF c₁ ⟶ (F.map (mapB φ).op.toLoc).toFunctor.obj (objF c₂))
    (mapB_id : ∀ c, mapB (𝟙 c) = 𝟙 (objB c))
    (mapB_comp : ∀ {c₁ c₂ c₃} (φ : c₁ ⟶ c₂) (ψ : c₂ ⟶ c₃), mapB (φ ≫ ψ) = mapB φ ≫ mapB ψ) :
    C ⥤ F.CoGrothendieck where
  obj c := ⟨objB c, objF c⟩
  map φ := ⟨mapB φ, mapF φ⟩
  map_id c := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (mapB_id c) (hsub _ _)
  map_comp φ ψ := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (mapB_comp φ ψ) (hsub _ _)

private def quotientStack_openTorsor_G_tot
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck ⥤
      StackActionQuotientTotal G A_U :=
  let _ : ModObj G.X P_pt.E := P_pt.act
  mkFunctorToCoGrothendieck
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A_U).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
    (fun {_ _ _} u v => coherentEquivariantMaps_hom_subsingleton G P_pt.E A_U hAU _ u v)
    (fun x => ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩)
    (fun x =>
      (coherentEquivariantMaps_scheme_equiv G P_pt.E A_U hAU
        ((torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩)).inverse.obj
          (Discrete.mk (quotientStack_openTorsor_pbFstMod G B P_pt x)))
    (fun φ => quotientStack_openTorsor_pbBaseMap G B P_pt φ)
    (fun {x _} φ =>
      (coherentEquivariantMaps_scheme_equiv G P_pt.E A_U hAU
        ((torsorTotalSpace G).obj ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩)).fullyFaithfulFunctor.preimage
          (Discrete.eqToHom (quotientStack_openTorsor_G_tot_map_eq G B P_pt X_U A_U hAU φ)))
    (fun x => quotientStack_openTorsor_pbBaseMap_id G B P_pt x)
    (fun φ ψ => quotientStack_openTorsor_pbBaseMap_comp G B P_pt φ ψ)

private lemma quotientStack_openTorsor_G_tot_full
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU).Full := by
  let _ : ModObj G.X P_pt.E := P_pt.act
  let _ : IsFppfGTorsor (G := G.X) P_pt.π := P_pt.isTorsor
  let F_B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  let eqv := fun Q => coherentEquivariantMaps_scheme_equiv G P_pt.E A_U hAU Q
  let mapB : ∀ (x : F_B.CoGrothendieck), x.base ⟶ B := fun x => x.fiber.down.as
  let pbTorsor : ∀ (x : F_B.CoGrothendieck), QuotientStackObj G.X (Over.mk (𝟙 S)) x.base :=
    fun x => QuotientStack.pullbackObj (mapB x) P_pt
  let pbObj : ∀ (x : F_B.CoGrothendieck), (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    fun x => ⟨x.base, pbTorsor x⟩
  let pbFstMod : ∀ (x : F_B.CoGrothendieck),
      (torsorTotalSpace G).obj (pbObj x) ⟶ { X := P_pt.E, mod := P_pt.act } := fun x =>
    { hom := pullback.fst P_pt.π (mapB x)
      isModHom := torsorPullbackFst_isModHom G P_pt (mapB x) }
  let pbBaseMap := fun {x y : F_B.CoGrothendieck} (φ : x ⟶ y) =>
    quotientStack_openTorsor_pbBaseMap G B P_pt φ
  have pbBaseMap_tot := fun {x y : F_B.CoGrothendieck} (φ : x ⟶ y) =>
    quotientStack_openTorsor_pbBaseMap_tot G B P_pt φ
  have hfull : (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU).Full := by
    refine ⟨?_⟩
    · -- Full
      intro x y m
      let f : x.base ⟶ y.base := m.base.base
      -- Extract `m` on equivariant maps: `(torsorTotalSpace G).map m.base ≫ pbFstMod y = pbFstMod x`
      have hm_eq : (torsorTotalSpace G).map m.base ≫ pbFstMod y = pbFstMod x := by
        have h1 := Discrete.eq_of_hom ((eqv ((torsorTotalSpace G).obj (pbObj x))).functor.map m.fiber)
        have hpre := coherentEquivariantMaps_scheme_equiv_precomp G P_pt.E A_U hAU
          ((torsorTotalSpace G).map m.base)
          ((eqv ((torsorTotalSpace G).obj (pbObj y))).inverse.obj (Discrete.mk (pbFstMod y)))
        have hc1 : ((eqv ((torsorTotalSpace G).obj (pbObj x))).functor.obj
            ((eqv ((torsorTotalSpace G).obj (pbObj x))).inverse.obj (Discrete.mk (pbFstMod x)))).as =
            pbFstMod x :=
          Discrete.eq_of_hom ((eqv _).counitIso.hom.app (Discrete.mk (pbFstMod x)))
        have hc2 : ((eqv ((torsorTotalSpace G).obj (pbObj y))).functor.obj
            ((eqv ((torsorTotalSpace G).obj (pbObj y))).inverse.obj (Discrete.mk (pbFstMod y)))).as =
            pbFstMod y :=
          Discrete.eq_of_hom ((eqv _).counitIso.hom.app (Discrete.mk (pbFstMod y)))
        exact (hc1.symm.trans (h1.trans (hpre.trans
          (congrArg (((torsorTotalSpace G).map m.base) ≫ ·) hc2)))).symm
      -- Show `f ≫ mapB y = mapB x` using `fppfTorsor_epi`
      have hfac : f ≫ mapB y = mapB x := by
        let _ : ModObj G.X (pullback P_pt.π (mapB x)) := (pbTorsor x).act
        let _ : IsFppfGTorsor (G := G.X) (pullback.snd P_pt.π (mapB x)) := (pbTorsor x).isTorsor
        apply fppfTorsor_epi (G := G.X) (pullback.snd P_pt.π (mapB x))
        let mu : pullback P_pt.π (mapB x) ⟶ pullback (pullback.snd P_pt.π (mapB y)) f :=
          m.base.fiber.u
        let fm : pullback P_pt.π (mapB x) ⟶ pullback P_pt.π (mapB y) :=
          ((torsorTotalSpace G).map m.base).hom
        have hmu_over : mu ≫ pullback.snd (pullback.snd P_pt.π (mapB y)) f =
            pullback.snd P_pt.π (mapB x) := m.base.fiber.overT
        have hfm_fst : fm ≫ pullback.fst P_pt.π (mapB y) = pullback.fst P_pt.π (mapB x) :=
          congrArg Mod.Hom.hom hm_eq
        have hπ_m : pullback.snd P_pt.π (mapB x) ≫ f = fm ≫ pullback.snd P_pt.π (mapB y) := by
          change pullback.snd P_pt.π (mapB x) ≫ f =
            (mu ≫ pullback.fst (pullback.snd P_pt.π (mapB y)) f) ≫ pullback.snd P_pt.π (mapB y)
          rw [Category.assoc, pullback.condition, ← Category.assoc, hmu_over]
        calc pullback.snd P_pt.π (mapB x) ≫ (f ≫ mapB y)
            = (pullback.snd P_pt.π (mapB x) ≫ f) ≫ mapB y := (Category.assoc _ _ _).symm
          _ = (fm ≫ pullback.snd P_pt.π (mapB y)) ≫ mapB y := by rw [hπ_m]
          _ = fm ≫ (pullback.snd P_pt.π (mapB y) ≫ mapB y) := Category.assoc _ _ _
          _ = fm ≫ (pullback.fst P_pt.π (mapB y) ≫ P_pt.π) := by rw [pullback.condition]
          _ = (fm ≫ pullback.fst P_pt.π (mapB y)) ≫ P_pt.π := (Category.assoc _ _ _).symm
          _ = pullback.fst P_pt.π (mapB x) ≫ P_pt.π := by rw [hfm_fst]
          _ = pullback.snd P_pt.π (mapB x) ≫ mapB x := pullback.condition
      let φ : x ⟶ y := ⟨f, Discrete.eqToHom hfac.symm⟩
      refine ⟨φ, ?_⟩
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        apply QuotientStackHom.ext
        let u₁ : pullback P_pt.π (mapB x) ⟶ pullback (pullback.snd P_pt.π (mapB y)) f :=
          (pbBaseMap φ).fiber.u
        let u₂ : pullback P_pt.π (mapB x) ⟶ pullback (pullback.snd P_pt.π (mapB y)) f :=
          m.base.fiber.u
        have hu₁_over : u₁ ≫ pullback.snd (pullback.snd P_pt.π (mapB y)) f =
            pullback.snd P_pt.π (mapB x) := (pbBaseMap φ).fiber.overT
        have hu₂_over : u₂ ≫ pullback.snd (pullback.snd P_pt.π (mapB y)) f =
            pullback.snd P_pt.π (mapB x) := m.base.fiber.overT
        change u₁ = u₂
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · have hL : (u₁ ≫ pullback.fst (pullback.snd P_pt.π (mapB y)) f) ≫
                pullback.fst P_pt.π (mapB y) = pullback.fst P_pt.π (mapB x) :=
              congrArg Mod.Hom.hom (pbBaseMap_tot φ)
            have hR : (u₂ ≫ pullback.fst (pullback.snd P_pt.π (mapB y)) f) ≫
                pullback.fst P_pt.π (mapB y) = pullback.fst P_pt.π (mapB x) :=
              congrArg Mod.Hom.hom hm_eq
            exact hL.trans hR.symm
          · have hs : pullback.fst (pullback.snd P_pt.π (mapB y)) f ≫
                pullback.snd P_pt.π (mapB y) =
                pullback.snd (pullback.snd P_pt.π (mapB y)) f ≫ f := pullback.condition
            rw [Category.assoc, hs, Category.assoc, hs, ← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ f) (hu₁_over.trans hu₂_over.symm)
        · exact hu₁_over.trans hu₂_over.symm
      · apply (eqv _).fullyFaithfulFunctor.map_injective
        exact Subsingleton.elim _ _
  exact hfull

private lemma quotientStack_openTorsor_G_tot_essSurj
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU).EssSurj := by
  let _ : ModObj G.X P_pt.E := P_pt.act
  let _ : IsFppfGTorsor (G := G.X) P_pt.π := P_pt.isTorsor
  let F_B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  let eqv := fun Q => coherentEquivariantMaps_scheme_equiv G P_pt.E A_U hAU Q
  let mapB : ∀ (x : F_B.CoGrothendieck), x.base ⟶ B := fun x => x.fiber.down.as
  let pbTorsor : ∀ (x : F_B.CoGrothendieck), QuotientStackObj G.X (Over.mk (𝟙 S)) x.base :=
    fun x => QuotientStack.pullbackObj (mapB x) P_pt
  let pbObj : ∀ (x : F_B.CoGrothendieck), (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    fun x => ⟨x.base, pbTorsor x⟩
  let pbFstMod : ∀ (x : F_B.CoGrothendieck),
      (torsorTotalSpace G).obj (pbObj x) ⟶ { X := P_pt.E, mod := P_pt.act } := fun x =>
    { hom := pullback.fst P_pt.π (mapB x)
      isModHom := torsorPullbackFst_isModHom G P_pt (mapB x) }
  let G_tot := quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU
  have hess : G_tot.EssSurj := by
    refine ⟨?_⟩
    · -- EssSurj
      intro z
      let U : Over S := z.base.base
      let Q : QuotientStackObj G.X (Over.mk (𝟙 S)) U := z.base.fiber
      let _ : ModObj G.X Q.E := Q.act
      let _ : IsFppfGTorsor (G := G.X) Q.π := Q.isTorsor
      let uMod : (torsorTotalSpace G).obj z.base ⟶ { X := P_pt.E, mod := P_pt.act } :=
        ((eqv ((torsorTotalSpace G).obj z.base)).functor.obj z.fiber).as
      let uHomQ : Q.E ⟶ P_pt.E := uMod.hom
      have hu_eqv : IsModHom G.X uHomQ := uMod.isModHom
      have hinv : γ[G.X, Q.E] ≫ (uHomQ ≫ P_pt.π) = snd G.X Q.E ≫ (uHomQ ≫ P_pt.π) := by
        rw [← Category.assoc, hu_eqv.smul_hom, Category.assoc, P_pt.isTorsor.actOver,
          ← Category.assoc]
        change ((G.X ◁ uHomQ) ≫ snd G.X P_pt.E) ≫ P_pt.π = _
        rw [whiskerLeft_snd, Category.assoc]
      obtain ⟨β, hβ, _⟩ := fppfTorsor_descend_invariant (G := G.X) Q.π (uHomQ ≫ P_pt.π) hinv
      let QU : QuotientStackObj G.X P_pt.E U :=
        { E := Q.E, π := Q.π, act := Q.act, isTorsor := Q.isTorsor,
          eps := uHomQ, isEquivariant := hu_eqv }
      obtain ⟨eQ, heQ⟩ := stackActionMixedTorsor_isoPullback G P_pt QU β hβ.symm
      let x : F_B.CoGrothendieck := ⟨U, ULift.up (Discrete.mk β)⟩
      -- Build the isomorphism `pbObj x ≅ z.base` in `(quotientSlice G.X Point).CoGrothendieck`
      have heQ_fst : eQ.hom ≫ pullback.fst P_pt.π β = uHomQ := by
        rw [heQ]; exact pullback.lift_fst _ _ _
      have heQ_snd : eQ.hom ≫ pullback.snd P_pt.π β = Q.π := by
        rw [heQ]; exact pullback.lift_snd _ _ _
      have heQ_eqv : @IsModHom _ _ _ _ _ _ G.X _ Q.E (pbTorsor x).E Q.act
          (pbTorsor x).act eQ.hom := by
        let _ : ModObj G.X (pullback P_pt.π β) := (pbTorsor x).act
        refine ⟨?_⟩
        apply pullback.hom_ext
        · have hR : γ[G.X, pullback P_pt.π β] ≫ pullback.fst P_pt.π β =
              (G.X ◁ pullback.fst P_pt.π β) ≫ γ[G.X, P_pt.E] :=
            (torsorPullbackFst_isModHom G P_pt β).smul_hom
          change (γ[G.X, Q.E] ≫ eQ.hom) ≫ pullback.fst P_pt.π β =
            ((G.X ◁ eQ.hom) ≫ γ[G.X, pullback P_pt.π β]) ≫ pullback.fst P_pt.π β
          rw [Category.assoc, heQ_fst, hu_eqv.smul_hom, Category.assoc, hR,
            ← whiskerLeft_comp_assoc, heQ_fst]
          rfl
        · have hR : γ[G.X, pullback P_pt.π β] ≫ pullback.snd P_pt.π β =
              snd G.X (pullback P_pt.π β) ≫ pullback.snd P_pt.π β := (pbTorsor x).isTorsor.actOver
          change (γ[G.X, Q.E] ≫ eQ.hom) ≫ pullback.snd P_pt.π β =
            ((G.X ◁ eQ.hom) ≫ γ[G.X, pullback P_pt.π β]) ≫ pullback.snd P_pt.π β
          rw [Category.assoc, heQ_snd, Q.isTorsor.actOver, Category.assoc, hR,
            ← Category.assoc (G.X ◁ eQ.hom), whiskerLeft_snd, Category.assoc, heQ_snd]
      let isoFiber : Q ≅ pbTorsor x :=
        @asIso _ _ _ _
          ({ u := eQ.hom
             overT := heQ_snd
             isIso := eQ.isIso_hom
             equivariant := heQ_eqv
             commutes := Over.mkIdTerminal.hom_ext _ _ } : Q ⟶ pbTorsor x)
          (IsGroupoid.all_isIso (C := QuotientStackObj G.X (Over.mk (𝟙 S)) U) _)
      let isoBase : pbObj x ≅ z.base :=
        (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).mapIso isoFiber.symm
      -- Check `(torsorTotalSpace G).map isoBase.hom ≫ uMod = pbFstMod x`
      have hisoBase_tot : (torsorTotalSpace G).map isoBase.hom ≫ uMod = pbFstMod x := by
        apply Mod.Hom.ext
        have h1 : (torsorTotalSpace G).map isoBase.inv =
            ({ hom := eQ.hom, isModHom := heQ_eqv } :
              (torsorTotalSpace G).obj z.base ⟶ (torsorTotalSpace G).obj (pbObj x)) := by
          apply Mod.Hom.ext
          let invId : pullback P_pt.π β ⟶ pullback (pullback.snd P_pt.π β) (𝟙 U) :=
            ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) U).app (pbTorsor x)).inv.u
          change (eQ.hom ≫ invId) ≫ pullback.fst (pullback.snd P_pt.π β) (𝟙 U) = eQ.hom
          have h2 : invId ≫ pullback.fst (pullback.snd P_pt.π β) (𝟙 U) = 𝟙 (pullback P_pt.π β) :=
            congrArg Mod.Hom.hom ((torsorTotalSpace G).map_id (pbObj x))
          rw [Category.assoc, h2, Category.comp_id]
        have h2 : (torsorTotalSpace G).map isoBase.inv ≫ pbFstMod x = uMod := by
          rw [h1]; apply Mod.Hom.ext; exact heQ_fst
        rw [← h2, ← Category.assoc, ← (torsorTotalSpace G).map_comp, isoBase.hom_inv_id,
          (torsorTotalSpace G).map_id, Category.id_comp]
      have hfibIso : Nonempty (G_tot.obj x ≅ z) := by
        let α_hom : (G_tot.obj x).fiber ⟶
            (coherentEquivariantMapsPrecomp G A_U ((torsorTotalSpace G).map isoBase.hom)).obj z.fiber :=
          (eqv _).fullyFaithfulFunctor.preimage (Discrete.eqToHom (by
            have hpre := coherentEquivariantMaps_scheme_equiv_precomp G P_pt.E A_U hAU
              ((torsorTotalSpace G).map isoBase.hom) z.fiber
            have hc1 : ((eqv _).functor.obj ((eqv _).inverse.obj (Discrete.mk (pbFstMod x)))).as =
                pbFstMod x :=
              Discrete.eq_of_hom ((eqv _).counitIso.hom.app (Discrete.mk (pbFstMod x)))
            change ((eqv _).functor.obj ((eqv _).inverse.obj (Discrete.mk (pbFstMod x)))).as =
              ((eqv _).functor.obj ((coherentEquivariantMapsPrecomp G A_U
                ((torsorTotalSpace G).map isoBase.hom)).obj z.fiber)).as
            rw [hpre, hc1, hisoBase_tot]))
        let α_inv : z.fiber ⟶
            (coherentEquivariantMapsPrecomp G A_U ((torsorTotalSpace G).map isoBase.inv)).obj (G_tot.obj x).fiber :=
          (eqv _).fullyFaithfulFunctor.preimage (Discrete.eqToHom (by
            have hpre := coherentEquivariantMaps_scheme_equiv_precomp G P_pt.E A_U hAU
              ((torsorTotalSpace G).map isoBase.inv) (G_tot.obj x).fiber
            have hc1 : ((eqv _).functor.obj ((eqv _).inverse.obj (Discrete.mk (pbFstMod x)))).as =
                pbFstMod x :=
              Discrete.eq_of_hom ((eqv _).counitIso.hom.app (Discrete.mk (pbFstMod x)))
            have htot_inv : (torsorTotalSpace G).map isoBase.inv ≫ pbFstMod x = uMod := by
              rw [← hisoBase_tot, ← Category.assoc, ← (torsorTotalSpace G).map_comp,
                isoBase.inv_hom_id, (torsorTotalSpace G).map_id, Category.id_comp]
            exact htot_inv.symm.trans
              ((congrArg (((torsorTotalSpace G).map isoBase.inv) ≫ ·) hc1.symm).trans hpre.symm)))
        refine ⟨{ hom := ⟨isoBase.hom, α_hom⟩
                  inv := ⟨isoBase.inv, α_inv⟩
                  hom_inv_id := by
                    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ isoBase.hom_inv_id ?_
                    apply (eqv _).fullyFaithfulFunctor.map_injective
                    exact Subsingleton.elim _ _
                  inv_hom_id := by
                    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ isoBase.inv_hom_id ?_
                    apply (eqv _).fullyFaithfulFunctor.map_injective
                    exact Subsingleton.elim _ _ }⟩
      exact ⟨x, hfibIso⟩
  exact hess

private lemma quotientStack_openTorsor_G_tot_isEquivalence
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU).IsEquivalence := by
  have hfaith : (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU).Faithful := by
    refine ⟨fun {x y φ ψ} hφψ => ?_⟩
    have hbase : φ.base = ψ.base := congrArg (fun m => m.base.base) hφψ
    exact Pseudofunctor.CoGrothendieck.Hom.ext φ ψ hbase Discrete.hom_eq
  exact ⟨hfaith,
    quotientStack_openTorsor_G_tot_full G B P_pt X_U A_U hAU,
    quotientStack_openTorsor_G_tot_essSurj G B P_pt X_U A_U hAU⟩

private lemma ofAlgSpace_to_ofSlice_total_id {S : Scheme.{u}} (B : Over S)
    (hFB_grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj ⟨U⟩))
    (hFB_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).IsStack (Scheme.fppfTopology.over S)) :
    (sliceExtensionTotalComparison (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).obj
      ⟨B.left, ((ofAlgSpace_to_ofSlice B hFB_grp hFB_stack).left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩⟩ =
      ⟨B, ULift.up (Discrete.mk (𝟙 B))⟩ := by
  cases B with | mk Bl Br Bh =>
  cases Br
  have hgen : ∀ (w₁ w₂ : Bl ⟶ S) (_ : w₁ = w₂)
      (f₁ : Over.mk w₁ ⟶ Over.mk Bh) (f₂ : Over.mk w₂ ⟶ Over.mk Bh),
      f₁.left = f₂.left →
      (⟨Over.mk w₁, ULift.up (Discrete.mk f₁)⟩ :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Over.mk Bh))).CoGrothendieck) =
        ⟨Over.mk w₂, ULift.up (Discrete.mk f₂)⟩ := by
    rintro w₁ _ rfl f₁ f₂ hf
    have : f₁ = f₂ := Over.OverMorphism.ext hf
    subst this; rfl
  rw [sliceExtensionTotalComparison_ofAlgSpace_to_ofSlice_obj]
  exact hgen (𝟙 Bl ≫ Bh) Bh (Category.id_comp Bh) (Over.homMk (𝟙 Bl) rfl) (𝟙 (Over.mk Bh)) rfl

lemma forget_isHomLift_id_base_left {S T : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {p q : F.CoGrothendieck} (φ : p ⟶ q)
    (hp : p.base.left = T) (hq : q.base.left = T)
    (_hlift : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 q.base) φ) :
    φ.base.left = eqToHom (hp.trans hq.symm) := by
  have hfac := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget F) (𝟙 q.base) φ
  have h1 : ∃ hab : (Pseudofunctor.CoGrothendieck.forget F).obj p =
      (Pseudofunctor.CoGrothendieck.forget F).obj q,
      ((Pseudofunctor.CoGrothendieck.forget F).map φ : _) = eqToHom hab :=
    ⟨_, by simpa using hfac⟩
  obtain ⟨hab, hφb⟩ := h1
  have h2 : ∀ {a b : Over S} (hab : a = b) (ha : a.left = T) (hb : b.left = T),
      (eqToHom hab).left = eqToHom (ha.trans hb.symm) := by
    rintro a _ rfl _ _; simp
  change ((Pseudofunctor.CoGrothendieck.forget F).map φ).left = _
  rw [hφb]
  exact h2 hab hp hq

private def equivProjectionIso {C D E B : Type*} [Category C] [Category D] [Category E] [Category B]
    (G : C ⥤ D) (e : E ≌ D) (pD : D ⥤ B) (pE : E ⥤ B) (pC : C ⥤ B)
    (hp : e.functor ⋙ pD = pE) (hG : G ⋙ pD = pC) :
    (G ⋙ e.inverse) ⋙ pE ≅ pC :=
  NatIso.ofComponents
    (fun x => (eqToIso hp.symm).app (e.inverse.obj (G.obj x)) ≪≫
      pD.mapIso (e.counitIso.app (G.obj x)) ≪≫ (eqToIso hG).app x)
    (fun {x y} φ => by
      subst hp; subst hG
      simp)

private lemma equivProjectionIso_mid_base_aux
    {C D D' E B : Type*} [Category C] [Category D] [Category D'] [Category E] [Category B]
    (G : C ⥤ D) (e : E ≌ D) (F_forget : D ⥤ D')
    (pD : D ⥤ B) (pD' : D' ⥤ B) (pE : E ⥤ B) (pC : C ⥤ B)
    (hp : e.functor ⋙ pD = pE) (hG : G ⋙ pD = pC) (hFF : F_forget ⋙ pD' = pD)
    (F1 : C ⥤ E) (F2 : E ⥤ D')
    (eα : F1 ≅ G ⋙ e.inverse) (eβ : F2 ≅ e.functor ⋙ F_forget)
    (x : C)
    (h1_eq : pD'.obj (F2.obj (F1.obj x)) = pE.obj (F1.obj x))
    (h2_eq : pE.obj (F1.obj x) = pC.obj x)
    (h3_eq : pC.obj x = pD'.obj (F_forget.obj (G.obj x)))
    (h1 : pD'.map (eβ.hom.app (F1.obj x)) ≫
      (eqToIso (show (e.functor ⋙ F_forget) ⋙ pD' = pE by rw [Functor.assoc, hFF, hp])).hom.app
        (F1.obj x) = eqToHom h1_eq)
    (h2 : pE.map (eα.hom.app x) ≫
      (equivProjectionIso G e pD pE pC hp hG).hom.app x = eqToHom h2_eq) :
    pD'.map ((eβ.app (F1.obj x) ≪≫ (e.functor ⋙ F_forget).mapIso (eα.app x) ≪≫
      F_forget.mapIso (e.counitIso.app (G.obj x))).hom) =
      eqToHom ((h1_eq.trans h2_eq).trans h3_eq) := by
  subst hFF; subst hp; subst hG
  simp [equivProjectionIso] at h1 h2 ⊢
  rw [h1, h2, eqToHom_trans]

def sliceExtension_iso_of_total_iso {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Scheme.{u}} {yL yR : (totalProj F).Fiber T}
    (isoTot : yL.1 ≅ yR.1)
    (hlift : isoTot.hom.base.left = eqToHom (yL.2.trans yR.2.symm)) :
    yL ≅ yR := by
  have hinv_left : isoTot.inv.base.left = eqToHom (yR.2.trans yL.2.symm) := by
    have hmul : isoTot.inv.base.left ≫ isoTot.hom.base.left = 𝟙 _ :=
      congrArg (fun m => m.base.left) isoTot.inv_hom_id
    rw [hlift] at hmul
    have haux : ∀ {A B : Scheme.{u}} (h : A = B) (f : B ⟶ A),
        f ≫ eqToHom h = 𝟙 B → f = eqToHom h.symm := by
      rintro A _ rfl f hf; simpa using hf
    exact haux (yL.2.trans yR.2.symm) isoTot.inv.base.left hmul
  have hLift : (totalProj F).IsHomLift (𝟙 T) isoTot.hom :=
    IsHomLift.of_fac (totalProj F) (𝟙 T) isoTot.hom yL.2 yR.2 (by
      change 𝟙 T = eqToHom yL.2.symm ≫ isoTot.hom.base.left ≫ eqToHom yR.2
      rw [hlift]
      have haux : ∀ {A B : Scheme.{u}} (h1 : A = T) (h2 : B = T),
          𝟙 T = eqToHom h1.symm ≫ eqToHom (h1.trans h2.symm) ≫ eqToHom h2 := by
        rintro A B rfl rfl; simp
      exact haux yL.2 yR.2)
  have hLiftInv : (totalProj F).IsHomLift (𝟙 T) isoTot.inv :=
    IsHomLift.of_fac (totalProj F) (𝟙 T) isoTot.inv yR.2 yL.2 (by
      change 𝟙 T = eqToHom yR.2.symm ≫ isoTot.inv.base.left ≫ eqToHom yL.2
      rw [hinv_left]
      have haux : ∀ {A B : Scheme.{u}} (h1 : A = T) (h2 : B = T),
          𝟙 T = eqToHom h2.symm ≫ eqToHom (h2.trans h1.symm) ≫ eqToHom h1 := by
        rintro A B rfl rfl; simp
      exact haux yL.2 yR.2)
  exact { hom := ⟨isoTot.hom, hLift⟩
          inv := ⟨isoTot.inv, hLiftInv⟩
          hom_inv_id := SliceExtension.hom_ext isoTot.hom_inv_id
          inv_hom_id := SliceExtension.hom_ext isoTot.inv_hom_id }

private lemma stackActionQuotientForget_comparison
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G X_U A_U).left ⋙
          sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
        sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X_U A_U).1 ⋙
          Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_U A_U),
      ∀ x, (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison _).obj x).base) (e.hom.app x) :=
  StackOver.ofSliceMap_comparison _ _ _ _ _

private lemma quotientStack_openTorsor_mid_base
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (α : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B) ⟶
      (stackActionQuotientSlicePresentation G X_U A_U).1)
    (eα : Pseudofunctor.CoGrothendieck.map α ≅
      quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU ⋙
        (stackActionQuotientSlicePresentation G X_U A_U).2.val.inverse)
    (heα : ∀ x,
      (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X_U A_U).1).map
          (eα.hom.app x) ≫
        (equivProjectionIso (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU)
          (stackActionQuotientSlicePresentation G X_U A_U).2.val
          (stackActionQuotientProjection G A_U)
          (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X_U A_U).1)
          (Pseudofunctor.CoGrothendieck.forget (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)))
          (stackActionQuotientSlicePresentation G X_U A_U).2.property rfl).hom.app x =
        𝟙 x.base)
    (xB : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck) :
    ∃ isoMid : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_U A_U)).obj
        ((Pseudofunctor.CoGrothendieck.map α).obj xB) ≅
        ⟨xB.base, QuotientStack.pullbackObj xB.fiber.down.as P_pt⟩,
      isoMid.hom.base = 𝟙 xB.base := by
  let P_U := stackActionQuotientSlicePresentation G X_U A_U
  let G_tot := quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU
  let F_forget := Pseudofunctor.CoGrothendieck.forget
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A_U).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have hG_BG : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) := by
    intro U
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let β := stackActionQuotientSliceForget G X_U A_U
  let eβ : Pseudofunctor.CoGrothendieck.map β ≅ P_U.2.val.functor ⋙ F_forget :=
    strongTransOfFibredFunctorIso hG_BG (P_U.2.val.functor ⋙ F_forget) (eqToIso P_U.2.property)
  have heβ := strongTransOfFibredFunctorIso_base hG_BG (P_U.2.val.functor ⋙ F_forget)
    (eqToIso P_U.2.property)
  let isoMid : (Pseudofunctor.CoGrothendieck.map β).obj ((Pseudofunctor.CoGrothendieck.map α).obj xB) ≅
      ⟨xB.base, QuotientStack.pullbackObj xB.fiber.down.as P_pt⟩ :=
    eβ.app ((Pseudofunctor.CoGrothendieck.map α).obj xB) ≪≫
      (P_U.2.val.functor ⋙ F_forget).mapIso (eα.app xB) ≪≫
      F_forget.mapIso (P_U.2.val.counitIso.app (G_tot.obj xB))
  refine ⟨isoMid, ?_⟩
  exact equivProjectionIso_mid_base_aux G_tot P_U.2.val F_forget
    (stackActionQuotientProjection G A_U)
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
    (Pseudofunctor.CoGrothendieck.forget P_U.1)
    (Pseudofunctor.CoGrothendieck.forget (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)))
    P_U.2.property rfl rfl
    (Pseudofunctor.CoGrothendieck.map α) (Pseudofunctor.CoGrothendieck.map β)
    eα eβ xB rfl rfl rfl (heβ ((Pseudofunctor.CoGrothendieck.map α).obj xB)) (heα xB)

private lemma coGrothendieck_ι_mapIso_hom_base_left {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : Over S} {x y : F.obj ⟨op B⟩} (e : x ≅ y) :
    ((Pseudofunctor.CoGrothendieck.ι F B).mapIso e).hom.base.left = 𝟙 B.left := rfl

private lemma ofSlice_eval_chain_aux
    {S : Scheme.{u}} (B : Over S)
    {F0 F1 F2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG0 : ∀ W : (Over S)ᵒᵖ, IsGroupoid (F0.obj ⟨W⟩))
    (hS0 : F0.IsStack (Scheme.fppfTopology.over S))
    (hG1 : ∀ W : (Over S)ᵒᵖ, IsGroupoid (F1.obj ⟨W⟩))
    (hS1 : F1.IsStack (Scheme.fppfTopology.over S))
    (hG2 : ∀ W : (Over S)ᵒᵖ, IsGroupoid (F2.obj ⟨W⟩))
    (hS2 : F2.IsStack (Scheme.fppfTopology.over S))
    (α : F0 ⟶ F1) (β : F1 ⟶ F2)
    (e_alg : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
      (StackOver.ofSlice F0 hG0 hS0))
    (e_slice : StackOver.Hom (StackOver.ofSlice F0 hG0 hS0) (StackOver.ofSlice F1 hG1 hS1))
    (e_forget : StackOver.Hom (StackOver.ofSlice F1 hG1 hS1) (StackOver.ofSlice F2 hG2 hS2))
    (eComp_α : Pseudofunctor.CoGrothendieck.map e_slice.left ⋙ sliceExtensionTotalComparison F1 ≅
      sliceExtensionTotalComparison F0 ⋙ Pseudofunctor.CoGrothendieck.map α)
    (heComp_α : ∀ x, (Pseudofunctor.CoGrothendieck.forget F1).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F0).obj x).base) (eComp_α.hom.app x))
    (eComp_β : Pseudofunctor.CoGrothendieck.map e_forget.left ⋙ sliceExtensionTotalComparison F2 ≅
      sliceExtensionTotalComparison F1 ⋙ Pseudofunctor.CoGrothendieck.map β)
    (heComp_β : ∀ x, (Pseudofunctor.CoGrothendieck.forget F2).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F1).obj x).base) (eComp_β.hom.app x))
    (target : F2.obj ⟨op B⟩)
    (isoMid23 : (Pseudofunctor.CoGrothendieck.map β).obj
        ((Pseudofunctor.CoGrothendieck.map α).obj
          ((sliceExtensionTotalComparison F0).obj
            ⟨B.left, (e_alg.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩⟩)) ≅
      (SliceExtension.mk (F := F2) B.hom target).1)
    (hmid23_left : isoMid23.hom.base.left =
      eqToHom ((e_alg.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩).2) :
    Nonempty ((((e_alg.left ≫ e_slice.left).vcomp e_forget.left).app ⟨op B.left⟩).toFunctor.obj
      ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (StackOver.ofSlice F2 hG2 hS2).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom target)) := by
  let y1 : (StackOver.ofSlice F0 hG0 hS0).X.toSchPseudofunctor.obj ⟨op B.left⟩ :=
    (e_alg.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩
  let y2 : (StackOver.ofSlice F1 hG1 hS1).X.toSchPseudofunctor.obj ⟨op B.left⟩ :=
    (e_slice.left.app ⟨op B.left⟩).toFunctor.obj y1
  let y3 : (StackOver.ofSlice F2 hG2 hS2).X.toSchPseudofunctor.obj ⟨op B.left⟩ :=
    (e_forget.left.app ⟨op B.left⟩).toFunctor.obj y2
  let a0 : (StackOver.ofSlice F0 hG0 hS0).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, y1⟩
  let a1 : (StackOver.ofSlice F1 hG1 hS1).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, y2⟩
  let isoComp : y3.1 ≅ (Pseudofunctor.CoGrothendieck.map β).obj
      ((Pseudofunctor.CoGrothendieck.map α).obj ((sliceExtensionTotalComparison F0).obj a0)) :=
    eComp_β.app a1 ≪≫ (Pseudofunctor.CoGrothendieck.map β).mapIso (eComp_α.app a0)
  let isoTot : y3.1 ≅ (SliceExtension.mk (F := F2) B.hom target).1 :=
    isoComp ≪≫ isoMid23
  have hβ_left : (eComp_β.hom.app a1).base.left = eqToHom (y3.2.trans y2.2.symm) :=
    forget_isHomLift_id_base_left (eComp_β.hom.app a1) y3.2 y2.2 (heComp_β a1)
  have hα_left : (eComp_α.hom.app a0).base.left = eqToHom (y2.2.trans y1.2.symm) :=
    forget_isHomLift_id_base_left (eComp_α.hom.app a0) y2.2 y1.2 (heComp_α a0)
  have hcomp_left : isoComp.hom.base.left = eqToHom (y3.2.trans y1.2.symm) :=
    (congrArg₂ (· ≫ ·) hβ_left hα_left).trans (eqToHom_trans _ _)
  have htot_left : isoTot.hom.base.left = eqToHom (y3.2.trans rfl) :=
    (congrArg₂ (· ≫ ·) hcomp_left hmid23_left).trans (eqToHom_trans _ _)
  exact ⟨sliceExtension_iso_of_total_iso isoTot htot_left⟩

private lemma quotientStack_openTorsor_mid23
    {S : Scheme.{u}} (G : Grp (Over S))
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (α : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B) ⟶
      (stackActionQuotientSlicePresentation G X_U A_U).1)
    (eα : Pseudofunctor.CoGrothendieck.map α ≅
      quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU ⋙
        (stackActionQuotientSlicePresentation G X_U A_U).2.val.inverse)
    (heα : ∀ x,
      (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X_U A_U).1).map
          (eα.hom.app x) ≫
        (equivProjectionIso (quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU)
          (stackActionQuotientSlicePresentation G X_U A_U).2.val
          (stackActionQuotientProjection G A_U)
          (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X_U A_U).1)
          (Pseudofunctor.CoGrothendieck.forget (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)))
          (stackActionQuotientSlicePresentation G X_U A_U).2.property rfl).hom.app x =
        𝟙 x.base)
    (xB : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck)
    (hxB_eq : xB = ⟨B, ULift.up (Discrete.mk (𝟙 B))⟩)
    (hxB_left : xB.base.left = B.left) :
    ∃ isoMid23 : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_U A_U)).obj
        ((Pseudofunctor.CoGrothendieck.map α).obj xB) ≅
        (SliceExtension.mk (F := quotientSlice G.X (Over.mk (𝟙 S))) B.hom P_pt).1,
      isoMid23.hom.base.left = eqToHom hxB_left := by
  let F_B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  let pbObj : F_B.CoGrothendieck → (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    fun x => ⟨x.base, QuotientStack.pullbackObj x.fiber.down.as P_pt⟩
  obtain ⟨isoMid, hmid_base⟩ :=
    quotientStack_openTorsor_mid_base G B P_pt X_U A_U hAU α eα heα xB
  let iso2b : pbObj xB ≅ ⟨B, QuotientStack.pullbackObj (𝟙 B) P_pt⟩ :=
    eqToIso (congrArg pbObj hxB_eq)
  let iso3 : (⟨B, QuotientStack.pullbackObj (𝟙 B) P_pt⟩ :
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ≅ ⟨B, P_pt⟩ :=
    (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) B).mapIso
      ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) B).app P_pt)
  let isoMid23 : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_U A_U)).obj
      ((Pseudofunctor.CoGrothendieck.map α).obj xB) ≅
      (SliceExtension.mk (F := quotientSlice G.X (Over.mk (𝟙 S))) B.hom P_pt).1 :=
    isoMid ≪≫ (iso2b ≪≫ iso3)
  refine ⟨isoMid23, ?_⟩
  have hmid_left : isoMid.hom.base.left = 𝟙 xB.base.left :=
    congrArg Over.Hom.left hmid_base
  have h2b_left : iso2b.hom.base.left = eqToHom hxB_left := by
    change (eqToHom (congrArg pbObj hxB_eq)).base.left = eqToHom hxB_left
    have h : ∀ {p q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
        (hp : p.base.left = B.left) (hq : q.base.left = B.left) (hpq : p = q),
        (eqToHom hpq).base.left = eqToHom (hp.trans hq.symm) := by
      rintro p _ hp hq rfl; simp
    exact h hxB_left rfl (congrArg pbObj hxB_eq)
  have h3_left : iso3.hom.base.left = 𝟙 B.left :=
    coGrothendieck_ι_mapIso_hom_base_left
      ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) B).app P_pt)
  have h3chain : ∀ {C D : Scheme.{u}} (h : C = D)
      (f2 : C ⟶ C) (f3 : C ⟶ D) (f4 : D ⟶ D),
      f2 = 𝟙 C → f3 = eqToHom h → f4 = 𝟙 D → f2 ≫ (f3 ≫ f4) = eqToHom h := by
    rintro C D rfl _ _ _ rfl rfl rfl; simp
  exact h3chain hxB_left isoMid.hom.base.left iso2b.hom.base.left iso3.hom.base.left
    hmid_left h2b_left h3_left

/-- For a quotient-stack point `P_pt : QuotientStackObj G.X Point B` (total space `U = P_pt.E`,
an fppf `G`-torsor over `B`), an fppf slice stack `X_U` with coherent `G`-action `A_U` equal to
the `G`-action on the points of `U`, and a classifying map `c_B` to `BG` compatible with `P_pt`
at `B`, there is a fibrewise equivalence from `B` (as a stack over `S`) to the action quotient
`stackActionQuotient G X_U A_U` whose composite to `BG` is isomorphic to `c_B`. -/
theorem quotientStack_openTorsor_equiv
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (P_pt : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X_U : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAU : A_U.action =
      (schemeActionPoints G P_pt.E ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (c_B : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
      (quotientStackOver G.X (Over.mk (𝟙 S))))
    (hc_B : Nonempty ((c_B.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P_pt))) :
    ∃ e : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
        (stackActionQuotient G X_U A_U),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor)
        (G := (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor))
        (e.left.vcomp (stackActionQuotientForget G X_U A_U).left) c_B.left) := by
  let _ : ModObj G.X P_pt.E := P_pt.act
  let _ : IsFppfGTorsor (G := G.X) P_pt.π := P_pt.isTorsor
  let _ : ModObj G.X B := ModObj.trivialAction G.X B
  obtain ⟨X_B, _, hXB_val, _, _⟩ := stackActionQuotient_ofScheme G B
  let F_B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  have hFB_grp : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj ⟨U⟩) := fun U =>
    hXB_val ▸ X_B.property.1 U
  have hFB_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).IsStack (Scheme.fppfTopology.over S) :=
    hXB_val ▸ X_B.property.2
  let G_tot := quotientStack_openTorsor_G_tot G B P_pt X_U A_U hAU
  have hG_equiv : G_tot.IsEquivalence :=
    quotientStack_openTorsor_G_tot_isEquivalence G B P_pt X_U A_U hAU
  -- Step 3: Transport `G_tot` into `P_U.1.CoGrothendieck` and apply `strongTrans_of_fibredFunctor`
  let P_U := stackActionQuotientSlicePresentation G X_U A_U
  have hPU := stackActionQuotient_isStack G X_U A_U P_U.1 P_U.2.val P_U.2.property
  let H_tot : F_B.CoGrothendieck ⥤ P_U.1.CoGrothendieck := G_tot ⋙ P_U.2.val.inverse
  have hH_equiv : H_tot.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hG_equiv P_U.2.val.isEquivalence_inverse
  let overIso : H_tot ⋙ Pseudofunctor.CoGrothendieck.forget P_U.1 ≅
      Pseudofunctor.CoGrothendieck.forget F_B :=
    equivProjectionIso G_tot P_U.2.val (stackActionQuotientProjection G A_U)
      (Pseudofunctor.CoGrothendieck.forget P_U.1) (Pseudofunctor.CoGrothendieck.forget F_B)
      P_U.2.property rfl
  obtain ⟨α, eα, heα⟩ := strongTrans_of_fibredFunctor hPU.1 H_tot overIso
  have hMap_equiv : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ eα.symm hH_equiv
  -- Fibrewise equivalence of `α` over every `U : Over S`
  have hα_fib : ∀ U : Over S, (α.app ⟨op U⟩).toFunctor.IsEquivalence := by
    intro U
    let M := Pseudofunctor.CoGrothendieck.map α
    have : M.IsEquivalence := hMap_equiv
    let ιF := Pseudofunctor.CoGrothendieck.ι F_B U
    let ιP := Pseudofunctor.CoGrothendieck.ι P_U.1 U
    have hM_ι : ∀ {x y : F_B.obj ⟨op U⟩} (f : x ⟶ y),
        M.map (ιF.map f) = ιP.map ((α.app ⟨op U⟩).toFunctor.map f) := by
      intro x y f
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change (α.app ⟨op U⟩).toFunctor.map (f ≫ (F_B.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫
          (α.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y =
        ((α.app ⟨op U⟩).toFunctor.map f ≫
          (P_U.1.mapId ⟨op U⟩).inv.toNatTrans.app ((α.app ⟨op U⟩).toFunctor.obj y)) ≫ 𝟙 _
      have hid : (F_B.mapId ⟨op U⟩).inv.toNatTrans.app y ≫
          (F_B.mapId ⟨op U⟩).hom.toNatTrans.app y = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app (F_B.mapId ⟨op U⟩) y
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp, Category.assoc,
        ← (α.app ⟨op U⟩).toFunctor.map_comp_assoc
          ((F_B.mapId ⟨op U⟩).inv.toNatTrans.app y) ((F_B.mapId ⟨op U⟩).hom.toNatTrans.app y), hid]
      erw [(α.app ⟨op U⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]
    have hιP_inj : ∀ {x y : P_U.1.obj ⟨op U⟩} {φ ψ : x ⟶ y},
        ιP.map φ = ιP.map ψ → φ = ψ := by
      have hgen : ∀ (FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
          {x y : FP.obj ⟨op U⟩} {φ ψ : x ⟶ y},
          (Pseudofunctor.CoGrothendieck.ι FP U).map φ =
            (Pseudofunctor.CoGrothendieck.ι FP U).map ψ → φ = ψ := by
        intro FP x y φ ψ h1
        have h2 : φ ≫ (FP.mapId ⟨op U⟩).inv.toNatTrans.app y =
            ψ ≫ (FP.mapId ⟨op U⟩).inv.toNatTrans.app y := by
          have hc := Pseudofunctor.CoGrothendieck.Hom.congr h1
          have hc' : φ ≫ (FP.mapId ⟨op U⟩).inv.toNatTrans.app y =
              (ψ ≫ (FP.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫ 𝟙 _ := hc
          rw [Category.comp_id] at hc'
          exact hc'
        have h3 := h2 =≫ ((FP.mapId ⟨op U⟩).hom.toNatTrans.app y)
        simpa [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] using h3
      intro x y φ ψ h
      exact hgen P_U.1 h
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro x y φ ψ _; exact Discrete.hom_eq
    · intro x y ψ
      let ψ' : M.obj (ιF.obj x) ⟶ M.obj (ιF.obj y) := ιP.map ψ
      obtain ⟨φ, hφ⟩ := M.map_surjective ψ'
      have hbase : φ.base = 𝟙 U := congrArg Pseudofunctor.CoGrothendieck.Hom.base hφ
      have hxy : x.down.as = y.down.as := by
        let gx : U ⟶ B := x.down.as
        let gy : U ⟶ B := y.down.as
        have h1 : gx = (φ.base : U ⟶ U) ≫ gy := Discrete.eq_of_hom φ.fiber
        rw [hbase] at h1
        exact h1.trans (Category.id_comp gy)
      refine ⟨Discrete.eqToHom hxy, hιP_inj ?_⟩
      have hφ_eq : ιF.map (Discrete.eqToHom hxy) = φ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase.symm ?_
        exact Discrete.hom_eq
      rw [← hM_ι (Discrete.eqToHom hxy), hφ_eq]
      exact hφ
    · intro y
      let pre : F_B.CoGrothendieck := M.objPreimage (ιP.obj y)
      let isoPre : M.obj pre ≅ ιP.obj y := M.objObjPreimageIso (ιP.obj y)
      let b : U ⟶ pre.base := isoPre.inv.base
      let xU : F_B.obj ⟨op U⟩ := (F_B.map b.op.toLoc).toFunctor.obj pre.fiber
      let cart : ιF.obj xU ⟶ pre := Pseudofunctor.CoGrothendieck.cartesianLift pre.fiber b
      let compIso : M.obj (ιF.obj xU) ⟶ ιP.obj y := M.map cart ≫ isoPre.hom
      have hcomp_base : compIso.base = 𝟙 U :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base isoPre.inv_hom_id
      let f_fib : (α.app ⟨op U⟩).toFunctor.obj xU ⟶ y :=
        compIso.fiber ≫ (eqToHom (congrArg (fun f : U ⟶ U =>
            (P_U.1.map f.op.toLoc).toFunctor.obj y) hcomp_base) :
          (P_U.1.map compIso.base.op.toLoc).toFunctor.obj y ⟶
            (P_U.1.map (𝟙 U).op.toLoc).toFunctor.obj y) ≫
          (P_U.1.mapId ⟨op U⟩).hom.toNatTrans.app y
      have : IsIso f_fib :=
        @IsGroupoid.all_isIso _ _ (hPU.1 (op U)) _ _ f_fib
      exact ⟨xU, ⟨asIso f_fib⟩⟩
  -- Step 4: Assemble `e : hB B.hom ⟶ stackActionQuotient G X_U A_U` and compare with `c_B`
  let e_alg := ofAlgSpace_to_ofSlice B hFB_grp hFB_stack
  let e_slice := StackOver.ofSliceMap hFB_grp hPU.1 hFB_stack hPU.2 α
  let e : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
      (stackActionQuotient G X_U A_U) :=
    Over.homMk (e_alg.left ≫ e_slice.left)
      ((Category.assoc e_alg.left e_slice.left _).trans
        ((congrArg (e_alg.left ≫ ·) (Over.w e_slice)).trans (Over.w e_alg)))
  have he_equiv : e.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have h1 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (ofAlgSpace_to_ofSlice_isFiberwiseEquiv B hFB_grp hFB_stack) T
    have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (StackOver.ofSliceMap_isFiberwiseEquiv hFB_grp hPU.1 hFB_stack hPU.2 α hα_fib) T
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
  obtain ⟨eComp_α, heComp_α⟩ :=
    StackOver.ofSliceMap_comparison hFB_grp hPU.1 hFB_stack hPU.2 α
  obtain ⟨eComp_β, heComp_β⟩ :=
    stackActionQuotientForget_comparison G X_U A_U
  obtain ⟨isoMid23, hmid23_left⟩ :=
    quotientStack_openTorsor_mid23 G B P_pt X_U A_U hAU α eα heα
      ((sliceExtensionTotalComparison F_B).obj
        ⟨B.left, (e_alg.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩⟩)
      (ofAlgSpace_to_ofSlice_total_id B hFB_grp hFB_stack)
      ((e_alg.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩).2
  have hEval := ofSlice_eval_chain_aux B hFB_grp hFB_stack hPU.1 hPU.2
    (fun U => by change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop); infer_instance)
    (quotientSlice_isStack G.X (Over.mk (𝟙 S)))
    α (stackActionQuotientSliceForget G X_U A_U)
    e_alg e_slice (stackActionQuotientForget G X_U A_U)
    eComp_α heComp_α eComp_β heComp_β P_pt isoMid23 hmid23_left
  refine ⟨e, he_equiv, ⟨strongTrans_iso_of_schemeStack B _ _ (hEval.some ≪≫ hc_B.some.symm)⟩⟩

end QuotientOpenTorsorEquiv

end HodgeAtoms.Stack
