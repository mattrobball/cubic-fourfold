module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison

/-!
# Auxiliary pullback and change-of-scalars lemmas for étale conormal chart naturality

1. `restrictScalarsIso_of_inv`: transport an isomorphism across `SheafOfModules.restrictScalars`
   along an isomorphism of ring sheaves.
2. `presheafOfModules_map_eq_apply`: elementwise congruence for `PresheafOfModules.map` without
   dependent-rewrite issues.
3. `stackFiniteLocallyFree_pullbackIso_comp`: naturality of `M.pullbackIso` along a composition
   `γ' ≫ f` via `stackFiniteLocallyFree_trans M f`.
4. `pullbackCompIsoOfCommSq_paste_flat`: coherence of `Scheme.Modules.pullbackCompIsoOfCommSq`
   for two horizontally pasted commutative squares of schemes.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport an isomorphism across `SheafOfModules.restrictScalars` along an isomorphism of ring
sheaves. -/
def restrictScalarsIso_of_inv {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}} (α : R₁ ≅ R₂)
    {M : SheafOfModules.{u + 1} R₁} {M' : SheafOfModules.{u + 1} R₂}
    (e : (SheafOfModules.restrictScalars α.inv).obj M ≅ M') :
    (SheafOfModules.restrictScalars α.hom).obj M' ≅ M := by
  let appIso : ∀ U : Cᵒᵖ,
      ((SheafOfModules.restrictScalars α.hom).obj M').val.obj U ≅ M.val.obj U := fun U =>
    LinearEquiv.toModuleIso (R := R₁.obj.obj U)
      (X₁ := ((SheafOfModules.restrictScalars α.hom).obj M').val.obj U)
      (X₂ := M.val.obj U)
      { toFun := fun x => (e.inv.val.app U).hom x
        invFun := fun y => (e.hom.val.app U).hom y
        left_inv := fun x => congrArg (fun φ => (φ.app U).hom x)
          (congrArg SheafOfModules.Hom.val e.inv_hom_id)
        right_inv := fun y => congrArg (fun φ => (φ.app U).hom y)
          (congrArg SheafOfModules.Hom.val e.hom_inv_id)
        map_add' := fun x y => map_add (e.inv.val.app U).hom x y
        map_smul' := fun r x => by
          have hsmul := map_smul (e.inv.val.app U).hom (α.hom.hom.app U r)
            (show M'.val.obj U from x)
          have hid : α.inv.hom.app U (α.hom.hom.app U r) = r :=
            congrArg (fun η => η.hom.app U r) α.hom_inv_id
          refine hsmul.trans ?_
          change (α.inv.hom.app U (α.hom.hom.app U r)) •
              (show M.val.obj U from (e.inv.val.app U).hom (show M'.val.obj U from x)) =
            r • (show M.val.obj U from (e.inv.val.app U).hom (show M'.val.obj U from x))
          rw [hid] }
  let presheafIso : ((SheafOfModules.restrictScalars α.hom).obj M').val ≅ M.val :=
    PresheafOfModules.isoMk appIso fun {_ _} f => by
      ext x
      exact PresheafOfModules.naturality_apply e.inv.val f x
  exact
    { hom := ⟨presheafIso.hom⟩
      inv := ⟨presheafIso.inv⟩
      hom_inv_id := SheafOfModules.hom_ext presheafIso.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext presheafIso.inv_hom_id }

/-- Elementwise congruence for `PresheafOfModules.map`. -/
theorem presheafOfModules_map_eq_apply {C : Type*} [Category* C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)
    {U V : Cᵒᵖ} {f g : U ⟶ V} (hfg : f = g) (x : M.obj U) :
    M.map f x = M.map g x := by
  subst hfg; rfl

/-- Naturality of `M.pullbackIso` along a composition `γ' ≫ f` in `Y.CoGrothendieck`, expressed
via `stackFiniteLocallyFree_trans M f`. -/
theorem stackFiniteLocallyFree_pullbackIso_comp {Y : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Y)
    {z y' y : Y.toSchPseudofunctor.CoGrothendieck} (γ' : z ⟶ y') (f : y' ⟶ y)
    (x : M.carrier.val.obj (op z)) :
    ((Scheme.Modules.pullback γ'.base).map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans M f).hom.hom)).app ⊤
      (((Scheme.Modules.pullbackComp γ'.base f.base).inv.app (M.pullback y).obj).app ⊤
        (((M.pullbackIso y).hom.app (op (Over.mk (γ' ≫ f)))).hom x)) =
      ((M.pullbackIso y').hom.app (op (Over.mk γ'))).hom x := by
  have hcomp := stackFiniteLocallyFree_trans_comp M γ' f
  have hval := congrArg (fun e : (FiniteLocallyFreeSheaf.pullback (γ' ≫ f).base).obj (M.pullback y) ≅
      M.pullback z => e.hom.hom.val.app (op ⊤)) hcomp
  change (stackFiniteLocallyFree_trans M (γ' ≫ f)).hom.hom.val.app (op ⊤) =
      (((FiniteLocallyFreeSheaf.pullbackComp γ'.base f.base).symm.app (M.pullback y)).hom.hom.val.app (op ⊤) ≫
        ((FiniteLocallyFreeSheaf.pullback γ'.base).mapIso (stackFiniteLocallyFree_trans M f)).hom.hom.val.app (op ⊤)) ≫
      (stackFiniteLocallyFree_trans M γ').hom.hom.val.app (op ⊤) at hval
  rw [stackFiniteLocallyFree_transApp_top_slice M (γ' ≫ f),
    stackFiniteLocallyFree_transApp_top_slice M γ'] at hval
  let pid := (Scheme.Modules.pullbackId z.base).app (M.pullback z).obj
  let R_iso : M.carrier.val.obj (op z) ≅ (M.pullback z).obj.val.obj (op ⊤) :=
    { hom := ((M.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))) ≫ pid.hom.val.app (op ⊤)
      inv := pid.inv.val.app (op ⊤) ≫ ((M.pullbackIso z).inv.app (op (Over.mk (𝟙 z))))
      hom_inv_id := by
        rw [Category.assoc]
        have h1 : pid.hom.val.app (op ⊤) ≫ pid.inv.val.app (op ⊤) = 𝟙 _ := by
          change (pid.hom ≫ pid.inv).val.app (op ⊤) = 𝟙 _
          rw [pid.hom_inv_id]; rfl
        rw [reassoc_of% h1]
        change ((M.pullbackIso z).hom ≫ (M.pullbackIso z).inv).app (op (Over.mk (𝟙 z))) = 𝟙 _
        rw [(M.pullbackIso z).hom_inv_id]; rfl
      inv_hom_id := by
        rw [Category.assoc]
        have h1 : ((M.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))) ≫
            ((M.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))) = 𝟙 _ := by
          change ((M.pullbackIso z).inv ≫ (M.pullbackIso z).hom).app (op (Over.mk (𝟙 z))) = 𝟙 _
          rw [(M.pullbackIso z).inv_hom_id]; rfl
        rw [reassoc_of% h1]
        change (pid.inv ≫ pid.hom).val.app (op ⊤) = 𝟙 _
        rw [pid.inv_hom_id]; rfl }
  let t : ((Scheme.Modules.pullback (γ' ≫ f).base).obj (M.pullback y).obj).val.obj (op ⊤) :=
    ((M.pullbackIso y).hom.app (op (Over.mk (γ' ≫ f)))).hom x
  let t0 : ((FiniteLocallyFreeSheaf.pullback (γ' ≫ f).base).obj (M.pullback y)).obj.val.obj (op ⊤) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (γ' ≫ f).base (M.pullback y)).symm).val.app (op ⊤) t
  have h1 := congrArg (fun m => m.hom t0) hval
  have hcancel : ∀ {A B : ModuleCat.{u} Γ(z.base, ⊤)} (e : A ≅ B) {a₁ a₂ : A},
      e.hom.hom a₁ = e.hom.hom a₂ → a₁ = a₂ := by
    intro A B e a₁ a₂ h
    have h' := congrArg e.inv.hom h
    have hi : ∀ a, e.inv.hom (e.hom.hom a) = a := fun a =>
      congrArg (fun φ => φ.hom a) e.hom_inv_id
    rwa [hi, hi] at h'
  have hleft : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (γ' ≫ f).base (M.pullback y))).val.app (op ⊤) t0 = t := by
    dsimp only [t0]
    exact congrArg (fun φ : (Scheme.Modules.pullback (γ' ≫ f).base).obj (M.pullback y).obj ⟶
        (Scheme.Modules.pullback (γ' ≫ f).base).obj (M.pullback y).obj => (φ.val.app (op ⊤)).hom t)
      (eqToHom_trans _ _)
  have hL : (((M.pullbackIso y).inv.app (op (Over.mk (γ' ≫ f)))).hom t) = x :=
    congrArg (fun η => (η.app (op (Over.mk (γ' ≫ f)))).hom x) (M.pullbackIso y).hom_inv_id
  have hR_arg :
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj γ'.base (M.pullback y'))).val.app (op ⊤) ≫
        (M.pullbackIso y').inv.app (op (Over.mk γ')))
        ((((FiniteLocallyFreeSheaf.pullback γ'.base).mapIso (stackFiniteLocallyFree_trans M f)).hom.hom.val.app (op ⊤))
          (((FiniteLocallyFreeSheaf.pullbackComp γ'.base f.base).inv.app (M.pullback y)).hom.val.app (op ⊤) t0)) =
      ((M.pullbackIso y').inv.app (op (Over.mk γ'))).hom
        (((Scheme.Modules.pullback γ'.base).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M f).hom.hom)).app ⊤
          (((Scheme.Modules.pullbackComp γ'.base f.base).inv.app (M.pullback y).obj).app ⊤ t)) := by
    apply congrArg ((M.pullbackIso y').inv.app (op (Over.mk γ'))).hom
    have hflf :
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (γ' ≫ f).base (M.pullback y)).symm ≫
          ((FiniteLocallyFreeSheaf.pullbackComp γ'.base f.base).inv.app (M.pullback y)).hom ≫
          ((FiniteLocallyFreeSheaf.pullback γ'.base).mapIso (stackFiniteLocallyFree_trans M f)).hom.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj γ'.base (M.pullback y')) :
          (Scheme.Modules.pullback (γ' ≫ f).base).obj (M.pullback y).obj ⟶
            (Scheme.Modules.pullback γ'.base).obj (M.pullback y').obj) =
        (Scheme.Modules.pullbackComp γ'.base f.base).inv.app (M.pullback y).obj ≫
          (Scheme.Modules.pullback γ'.base).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M f).hom.hom) := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
        FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
        show ((FiniteLocallyFreeSheaf.pullback γ'.base).mapIso (stackFiniteLocallyFree_trans M f)).hom.hom =
          ((FiniteLocallyFreeSheaf.pullback γ'.base).map (stackFiniteLocallyFree_trans M f).hom).hom from rfl,
        FiniteLocallyFreeSheaf.pullback_map_hom, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    exact congrArg (fun m => m.app ⊤ t) hflf
  have hmid : x =
      ((M.pullbackIso y').inv.app (op (Over.mk γ'))).hom
        (((Scheme.Modules.pullback γ'.base).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M f).hom.hom)).app ⊤
          (((Scheme.Modules.pullbackComp γ'.base f.base).inv.app (M.pullback y).obj).app ⊤ t)) := by
    apply hcancel R_iso
    refine Eq.trans (congrArg R_iso.hom.hom hL.symm) ?_
    refine (Eq.trans (congrArg (fun w => R_iso.hom.hom (((M.pullbackIso y).inv.app (op (Over.mk (γ' ≫ f)))).hom w))
      hleft.symm) ?_)
    refine h1.trans ?_
    exact congrArg R_iso.hom.hom hR_arg
  have hfinal := congrArg ((M.pullbackIso y').hom.app (op (Over.mk γ'))).hom hmid.symm
  have hrinv : ∀ w, ((M.pullbackIso y').hom.app (op (Over.mk γ'))).hom
      (((M.pullbackIso y').inv.app (op (Over.mk γ'))).hom w) = w := fun w =>
    congrArg (fun η => (η.app (op (Over.mk γ'))).hom w) (M.pullbackIso y').inv_hom_id
  exact (hrinv _).symm.trans hfinal

/-- Coherence identity comparing iterated pullbacks around two horizontally pasted commutative
squares of schemes. -/
theorem pullbackCompIsoOfCommSq_paste_flat {T' W U' U P' P : Scheme.{u}}
    (t : T' ⟶ W) (p' : W ⟶ P') (r : P' ⟶ P) (p : W ⟶ P) (hp : p = p' ≫ r)
    (q' : T' ⟶ U') (g : U' ⟶ U) (q : T' ⟶ U) (hq : q' ≫ g = q)
    (j' : U' ⟶ P') (j : U ⟶ P) (hsq : j' ≫ r = g ≫ j)
    (w' : t ≫ p' = q' ≫ j') (w : t ≫ p = q ≫ j) (M : P.Modules) :
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨w⟩).hom.app M ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app ((Scheme.Modules.pullback j).obj M) ≫
        (Scheme.Modules.pullbackComp q' g).inv.app ((Scheme.Modules.pullback j).obj M) ≫
        (Scheme.Modules.pullback q').map
          ((Scheme.Modules.pullbackComp g j).hom.app M ≫
            (Scheme.Modules.pullbackCongr hsq.symm).hom.app M ≫
            (Scheme.Modules.pullbackComp j' r).inv.app M) =
      (Scheme.Modules.pullback t).map
          ((Scheme.Modules.pullbackCongr hp).hom.app M ≫
            (Scheme.Modules.pullbackComp p' r).inv.app M) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨w'⟩).hom.app ((Scheme.Modules.pullback r).obj M) := by
  subst hp hq
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Scheme.Modules.pullbackCongr,
    eqToIso_refl, Iso.refl_hom, NatTrans.id_app, eqToIso.hom, eqToHom_app, Category.id_comp,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackComp p' r).hom.app M))]
  have hcancelR :
      (Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackComp p' r).hom.app M) ≫
        (Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackComp p' r).inv.app M) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hcancelR]
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  have hleft :
      (Scheme.Modules.pullbackComp (t ≫ p') r).hom.app M ≫
        eqToHom (by rw [Category.assoc] :
          (Scheme.Modules.pullback ((t ≫ p') ≫ r)).obj M =
            (Scheme.Modules.pullback (t ≫ p' ≫ r)).obj M) ≫
        eqToHom (by rw [w] :
          (Scheme.Modules.pullback (t ≫ p' ≫ r)).obj M =
            (Scheme.Modules.pullback ((q' ≫ g) ≫ j)).obj M) ≫
        (Scheme.Modules.pullbackComp (q' ≫ g) j).inv.app M ≫
        (Scheme.Modules.pullbackComp q' g).inv.app ((Scheme.Modules.pullback j).obj M) ≫
        (Scheme.Modules.pullback q').map ((Scheme.Modules.pullbackComp g j).hom.app M) ≫
        (Scheme.Modules.pullback q').map
          (eqToHom (by rw [hsq.symm] :
            (Scheme.Modules.pullback (g ≫ j)).obj M =
              (Scheme.Modules.pullback (j' ≫ r)).obj M)) ≫
        (Scheme.Modules.pullback q').map ((Scheme.Modules.pullbackComp j' r).inv.app M) =
      eqToHom (by rw [w'] :
          (Scheme.Modules.pullback (t ≫ p')).obj ((Scheme.Modules.pullback r).obj M) =
            (Scheme.Modules.pullback (q' ≫ j')).obj ((Scheme.Modules.pullback r).obj M)) ≫
        (Scheme.Modules.pullbackComp q' j').inv.app ((Scheme.Modules.pullback r).obj M) := by
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
      Iso.inv_hom_id_app_assoc]
    have hstep1 :
        (Scheme.Modules.pullbackComp q' (g ≫ j)).inv.app M ≫
          (Scheme.Modules.pullback q').map
            (eqToHom (by rw [hsq.symm] :
              (Scheme.Modules.pullback (g ≫ j)).obj M =
                (Scheme.Modules.pullback (j' ≫ r)).obj M)) =
        eqToHom (by rw [hsq.symm] :
            (Scheme.Modules.pullback (q' ≫ g ≫ j)).obj M =
              (Scheme.Modules.pullback (q' ≫ j' ≫ r)).obj M) ≫
          (Scheme.Modules.pullbackComp q' (j' ≫ r)).inv.app M := by
      simpa [Scheme.Modules.pullbackCongr] using
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app q' hsq.symm M
    rw [reassoc_of% hstep1,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app]
    simp only [eqToHom_trans_assoc]
    have hstep2 :
        (Scheme.Modules.pullbackComp (t ≫ p') r).hom.app M ≫
          eqToHom (by rw [w'] : (Scheme.Modules.pullback ((t ≫ p') ≫ r)).obj M =
            (Scheme.Modules.pullback ((q' ≫ j') ≫ r)).obj M) ≫
          (Scheme.Modules.pullbackComp (q' ≫ j') r).inv.app M =
        eqToHom (by rw [w'] :
          (Scheme.Modules.pullback (t ≫ p')).obj ((Scheme.Modules.pullback r).obj M) =
            (Scheme.Modules.pullback (q' ≫ j')).obj ((Scheme.Modules.pullback r).obj M)) := by
      have hcongr := Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app w' r M
      rw [← cancel_mono ((Scheme.Modules.pullbackComp (q' ≫ j') r).hom.app M)]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      simpa [Scheme.Modules.pullbackCongr] using hcongr.symm
    exact (reassoc_of% hstep2) ((Scheme.Modules.pullbackComp q' j').inv.app ((Scheme.Modules.pullback r).obj M))
  exact congrArg ((Scheme.Modules.pullbackComp t p').hom.app ((Scheme.Modules.pullback r).obj M) ≫ ·) hleft

end HodgeAtoms.Stack
