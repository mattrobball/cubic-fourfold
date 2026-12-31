module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem schemeStackMap_comp_iso_naturality {UW T0 : Scheme.{u}} {V : StackInGroupoids.{u}}
    (A : StackInGroupoids.Hom (schemeStack UW) V)
    (rV : StackInGroupoids.Hom (schemeStack T0) V)
    {S : Scheme.{u}} (m1 : S ⟶ UW) (m2 : S ⟶ T0)
    (e : (A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)) ≅
      (rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))
    (anatA : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack UW).toSchPseudofunctor.obj ⟨op c⟩),
      (A.app ⟨op b⟩).toFunctor.obj
          (((schemeStack UW).toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj u) ≅
        (V.toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj
          ((A.app ⟨op c⟩).toFunctor.obj u))
    (anatR : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack T0).toSchPseudofunctor.obj ⟨op c⟩),
      (rV.app ⟨op b⟩).toFunctor.obj
          (((schemeStack T0).toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj u) ≅
        (V.toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj
          ((rV.app ⟨op c⟩).toFunctor.obj u))
    (hanatA : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack UW).toSchPseudofunctor.obj ⟨op c⟩),
      (anatA χ u).hom =
        ((Cat.Hom.toNatIso (A.naturality χ.op.toLoc)).app u).hom)
    (hanatR : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack T0).toSchPseudofunctor.obj ⟨op c⟩),
      (anatR χ u).hom =
        ((Cat.Hom.toNatIso (rV.naturality χ.op.toLoc)).app u).hom)
    (compIso : ∀ (b : Scheme.{u}) (ψ : b ⟶ S),
      (((HodgeAtoms.schemeStackMap m1).vcomp A).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ψ)) ≅
        (((HodgeAtoms.schemeStackMap m2).vcomp rV).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ψ)))
    (appIso : ∀ b : Scheme.{u},
      ((HodgeAtoms.schemeStackMap m1).vcomp A).app ⟨op b⟩ ≅
        ((HodgeAtoms.schemeStackMap m2).vcomp rV).app ⟨op b⟩)
    (hcompIso : ∀ (b : Scheme.{u}) (ψ : b ⟶ S), (compIso b ψ).hom =
      (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
        ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
        (anatR ψ (ULift.up (Discrete.mk m2))).inv)
    (happIso : ∀ (b : Scheme.{u}) (ψ : b ⟶ S),
      (appIso b).hom.toNatTrans.app (ULift.up (Discrete.mk ψ)) = (compIso b ψ).hom)
    {a b : LocallyDiscrete Schemeᵒᵖ} (f : a ⟶ b) :
    (schemeStack S).toSchPseudofunctor.map f ◁ (appIso b.as.unop).hom ≫
        (((HodgeAtoms.schemeStackMap m2).vcomp rV).naturality f).hom =
      (((HodgeAtoms.schemeStackMap m1).vcomp A).naturality f).hom ≫
        (appIso a.as.unop).hom ▷ V.toSchPseudofunctor.map f := by
    ext x
    obtain ⟨⟨ψ⟩⟩ := x
    change ((appIso b.as.unop).hom.toNatTrans.app
          (ULift.up (Discrete.mk (f.as.unop ≫ ψ)))) ≫
        (((HodgeAtoms.schemeStackMap m2).vcomp rV).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) =
      (((HodgeAtoms.schemeStackMap m1).vcomp A).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) ≫
        (V.toSchPseudofunctor.map f).toFunctor.map
          ((appIso a.as.unop).hom.toNatTrans.app (ULift.up (Discrete.mk ψ)))
    rw [happIso, happIso]
    have hθnat : (((HodgeAtoms.schemeStackMap m2).vcomp rV).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) =
        (rV.app b).toFunctor.map
            (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
              (ULift.up (Discrete.mk ψ))) ≫
          (rV.naturality f).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap m2).app a).toFunctor.obj
              (ULift.up (Discrete.mk ψ))) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
    have hηnat : (((HodgeAtoms.schemeStackMap m1).vcomp A).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) =
        (A.app b).toFunctor.map
            (((HodgeAtoms.schemeStackMap m1).naturality f).hom.toNatTrans.app
              (ULift.up (Discrete.mk ψ))) ≫
          (A.naturality f).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap m1).app a).toFunctor.obj
              (ULift.up (Discrete.mk ψ))) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
    haveI : ∀ (x y : (schemeStack UW).toSchPseudofunctor.obj ⟨op b.as.unop⟩),
        Subsingleton (x ⟶ y) :=
      fun x y => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj UW).obj (op b.as.unop))) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj UW).obj (op b.as.unop))) := y
        exact ⟨fun α β => Subsingleton.elim (α := x'.down ⟶ y'.down) α β⟩
    haveI : ∀ (x y : (schemeStack T0).toSchPseudofunctor.obj ⟨op b.as.unop⟩),
        Subsingleton (x ⟶ y) :=
      fun x y => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj (op b.as.unop))) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj (op b.as.unop))) := y
        exact ⟨fun α β => Subsingleton.elim (α := x'.down ⟶ y'.down) α β⟩
    have hssm1 : ((HodgeAtoms.schemeStackMap m1).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) =
        eqToHom (congrArg (fun χ : b.as.unop ⟶ UW => ULift.up.{u + 1} (Discrete.mk χ))
          (Category.assoc f.as.unop ψ m1)) :=
      Subsingleton.elim _ _
    have hssm2 : ((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk ψ)) =
        eqToHom (congrArg (fun χ : b.as.unop ⟶ T0 => ULift.up.{u + 1} (Discrete.mk χ))
          (Category.assoc f.as.unop ψ m2)) :=
      Subsingleton.elim _ _
    have hUWmp : (((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc
          f.as.unop.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk m1))) =
        eqToHom (congrArg (fun χ : b.as.unop ⟶ UW => ULift.up.{u + 1} (Discrete.mk χ))
          (Category.assoc f.as.unop ψ m1)) :=
      Subsingleton.elim _ _
    have hT0mp : (((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc
          f.as.unop.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk m2))) =
        eqToHom (congrArg (fun χ : b.as.unop ⟶ T0 => ULift.up.{u + 1} (Discrete.mk χ))
          (Category.assoc f.as.unop ψ m2)) :=
      Subsingleton.elim _ _
    have hSA : (anatA (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m1))).hom ≫
        (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
          ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).hom =
      (A.app b).toFunctor.map
          (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app (ULift.up (Discrete.mk m1))).hom ≫
        (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
        (V.toSchPseudofunctor.map f).toFunctor.map
          (anatA ψ (ULift.up (Discrete.mk m1))).hom := by
      have h0 := congrArg (fun t => t.toNatTrans.app (ULift.up (Discrete.mk m1)))
        (A.naturality_comp ψ.op.toLoc f.as.unop.op.toLoc)
      change (A.naturality (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).hom.toNatTrans.app
            (ULift.up (Discrete.mk m1)) ≫
          ((V.toSchPseudofunctor.mapComp ψ.op.toLoc
            f.as.unop.op.toLoc).hom.toNatTrans.app
            ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))) =
        (A.app b).toFunctor.map
            (((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc
              f.as.unop.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk m1))) ≫
          eqToHom rfl ≫
          (A.naturality f.as.unop.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (ψ ≫ m1))) ≫
          eqToHom rfl ≫
          (V.toSchPseudofunctor.map f).toFunctor.map
            ((A.naturality ψ.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk m1))) ≫
          eqToHom rfl at h0
      rw (config := { transparency := .default }) [eqToHom_refl, Category.id_comp,
        eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at h0
      rw (config := { transparency := .default }) [hanatA, hanatA, hanatA]
      exact h0
    have hSRhom : (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).hom ≫
        (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
          ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).hom =
      (rV.app b).toFunctor.map
          (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app (ULift.up (Discrete.mk m2))).hom ≫
        (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom ≫
        (V.toSchPseudofunctor.map f).toFunctor.map
          (anatR ψ (ULift.up (Discrete.mk m2))).hom := by
      have h0 := congrArg (fun t => t.toNatTrans.app (ULift.up (Discrete.mk m2)))
        (rV.naturality_comp ψ.op.toLoc f.as.unop.op.toLoc)
      change (rV.naturality (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).hom.toNatTrans.app
            (ULift.up (Discrete.mk m2)) ≫
          ((V.toSchPseudofunctor.mapComp ψ.op.toLoc
            f.as.unop.op.toLoc).hom.toNatTrans.app
            ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))) =
        (rV.app b).toFunctor.map
            (((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc
              f.as.unop.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk m2))) ≫
          eqToHom rfl ≫
          (rV.naturality f.as.unop.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (ψ ≫ m2))) ≫
          eqToHom rfl ≫
          (V.toSchPseudofunctor.map f).toFunctor.map
            ((rV.naturality ψ.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk m2))) ≫
          eqToHom rfl at h0
      rw (config := { transparency := .default }) [eqToHom_refl, Category.id_comp,
        eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at h0
      rw (config := { transparency := .default }) [hanatR, hanatR, hanatR]
      exact h0
    have hSRiso : anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2)) ≪≫
        (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
          ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))) =
      (rV.app b).toFunctor.mapIso
          (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app (ULift.up (Discrete.mk m2))) ≪≫
        anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2))) ≪≫
        (V.toSchPseudofunctor.map f).toFunctor.mapIso
          (anatR ψ (ULift.up (Discrete.mk m2))) :=
      Iso.ext hSRhom
    have hSRinv : (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
          ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).inv ≫
          (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv =
        (V.toSchPseudofunctor.map f).toFunctor.map
            (anatR ψ (ULift.up (Discrete.mk m2))).inv ≫
          ((anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).inv ≫
            ((rV.app b).toFunctor.mapIso
              (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m2)))).inv) := by
      exact (congrArg (fun i => i.hom) (congrArg Iso.symm hSRiso)).trans (Category.assoc _ _ _)
    have hSM : (V.toSchPseudofunctor.map
          (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.map e.hom ≫
          (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
            ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).hom =
        (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
            ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).hom ≫
          (V.toSchPseudofunctor.map f).toFunctor.map
            ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom :=
      ((V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc).hom.toNatTrans.naturality
        e.hom)
    have hSM2 : (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
          ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).inv ≫
          (V.toSchPseudofunctor.map
            (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.map e.hom =
        (V.toSchPseudofunctor.map f).toFunctor.map
            ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
          (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
            ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).inv := by
      refine (Iso.inv_comp_eq _).mpr ?_
      rw (config := { transparency := .default }) [← Category.assoc, ← hSM, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hAmapEq : (A.app b).toFunctor.map
            (((HodgeAtoms.schemeStackMap m1).naturality f).hom.toNatTrans.app
              (ULift.up (Discrete.mk ψ))) =
        (A.app b).toFunctor.map
          (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app (ULift.up (Discrete.mk m1))).hom :=
      congrArg (A.app b).toFunctor.map (hssm1.trans hUWmp.symm)
    have hrVmapEq : (rV.app b).toFunctor.map
            (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
              (ULift.up (Discrete.mk ψ))) =
        ((rV.app b).toFunctor.mapIso
          (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app (ULift.up (Discrete.mk m2)))).hom :=
      congrArg (rV.app b).toFunctor.map (hssm2.trans hT0mp.symm)
    have step1 : (compIso b.as.unop (f.as.unop ≫ ψ)).hom ≫
          (((HodgeAtoms.schemeStackMap m2).vcomp rV).naturality f).hom.toNatTrans.app
            (ULift.up (Discrete.mk ψ)) =
        (anatA (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m1))).hom ≫
            ((V.toSchPseudofunctor.map
              (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom := by
          rw [hθnat]
          rw [hcompIso]
          have hfactorR : (rV.naturality f).hom.toNatTrans.app
                (((HodgeAtoms.schemeStackMap m2).app a).toFunctor.obj
                  (ULift.up (Discrete.mk ψ))) =
              (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom := by
            have hobj : ((HodgeAtoms.schemeStackMap m2).app a).toFunctor.obj
                  (ULift.up (Discrete.mk ψ)) =
                ULift.up (Discrete.mk (ψ ≫ m2)) :=
              schemeStackMap_app_obj_point m2 ψ
            cases hobj
            exact (hanatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).symm
          exact (Category.assoc _ _ _).trans
            ((congrArg (CategoryStruct.comp
              (anatA (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m1))).hom)
              (Category.assoc _ _ _)).trans
            (congrArg (fun t => (anatA (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m1))).hom ≫
                ((V.toSchPseudofunctor.map
                  (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
                (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
                (rV.app b).toFunctor.map
                  (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                    (ULift.up (Discrete.mk ψ))) ≫ t) hfactorR))
    have step2 : (anatA (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m1))).hom ≫
            ((V.toSchPseudofunctor.map
              (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom =
        (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
              ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).inv ≫
            ((V.toSchPseudofunctor.map
              (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom := by
          have h := congrArg (fun t => t ≫
              (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc
                f.as.unop.op.toLoc)).app
                ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).inv) ≫
              ((V.toSchPseudofunctor.map
                (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
              (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
              (rV.app b).toFunctor.map
                (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                  (ULift.up (Discrete.mk ψ))) ≫
              (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom) hSA
          repeat (rw (config := { transparency := .default }) [Category.assoc] at h)
          rw (config := { transparency := .default }) [Iso.hom_inv_id_assoc] at h
          exact h
    have step3 : (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
              ((A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)))).inv ≫
            ((V.toSchPseudofunctor.map
              (ψ.op.toLoc ≫ f.as.unop.op.toLoc)).toFunctor.mapIso e).hom ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom =
        (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
              ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).inv ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom := by
          have h := congrArg (fun t => (A.app b).toFunctor.map
                (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                  (ULift.up (Discrete.mk m1))).hom ≫
              (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
              (V.toSchPseudofunctor.map f).toFunctor.map
                (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫ t ≫
              (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
              (rV.app b).toFunctor.map
                (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                  (ULift.up (Discrete.mk ψ))) ≫
              (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom) hSM2
          repeat (rw (config := { transparency := .default }) [Category.assoc] at h)
          exact h
    have step4 : (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
              ((rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2)))).inv ≫
            (anatR (f.as.unop ≫ ψ) (ULift.up (Discrete.mk m2))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom =
        (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatR ψ (ULift.up (Discrete.mk m2))).inv ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).inv ≫
            ((rV.app b).toFunctor.mapIso
              (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m2)))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom := by
          have h := congrArg (fun t => (A.app b).toFunctor.map
                (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                  (ULift.up (Discrete.mk m1))).hom ≫
              (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
              (V.toSchPseudofunctor.map f).toFunctor.map
                (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
              (V.toSchPseudofunctor.map f).toFunctor.map
                ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫ t ≫
              (rV.app b).toFunctor.map
                (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                  (ULift.up (Discrete.mk ψ))) ≫
              (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom) hSRinv
          repeat (rw (config := { transparency := .default }) [Category.assoc] at h)
          exact h
    have step5 : (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatR ψ (ULift.up (Discrete.mk m2))).inv ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).inv ≫
            ((rV.app b).toFunctor.mapIso
              (((Cat.Hom.toNatIso ((schemeStack T0).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m2)))).inv ≫
            (rV.app b).toFunctor.map
              (((HodgeAtoms.schemeStackMap m2).naturality f).hom.toNatTrans.app
                (ULift.up (Discrete.mk ψ))) ≫
            (anatR f.as.unop (ULift.up (Discrete.mk (ψ ≫ m2)))).hom =
        (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatR ψ (ULift.up (Discrete.mk m2))).inv := by
          rw (config := { transparency := .default }) [hrVmapEq]
          repeat (rw (config := { transparency := .default }) [Category.assoc])
          rw (config := { transparency := .default }) [Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id]
          try exact rfl
    have step6 : (A.app b).toFunctor.map
              (((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc f.as.unop.op.toLoc))).app
                (ULift.up (Discrete.mk m1))).hom ≫
            (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              (anatR ψ (ULift.up (Discrete.mk m2))).inv =
        (((HodgeAtoms.schemeStackMap m1).vcomp A).naturality f).hom.toNatTrans.app
              (ULift.up (Discrete.mk ψ)) ≫
            (V.toSchPseudofunctor.map f).toFunctor.map ((compIso a.as.unop ψ).hom) := by
          have hfactor : (A.naturality f).hom.toNatTrans.app
                (((HodgeAtoms.schemeStackMap m1).app a).toFunctor.obj
                  (ULift.up (Discrete.mk ψ))) =
              (anatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).hom := by
            have hobj : ((HodgeAtoms.schemeStackMap m1).app a).toFunctor.obj
                  (ULift.up (Discrete.mk ψ)) =
                ULift.up (Discrete.mk (ψ ≫ m1)) :=
              schemeStackMap_app_obj_point m1 ψ
            cases hobj
            exact (hanatA f.as.unop (ULift.up (Discrete.mk (ψ ≫ m1)))).symm
          rw [hηnat, hAmapEq, hcompIso]
          refine Eq.trans ?_ (congrArg (fun t => ((A.app b).toFunctor.map
              ((Cat.Hom.toNatIso ((schemeStack UW).toSchPseudofunctor.mapComp ψ.op.toLoc
                f.as.unop.op.toLoc)).app
                (ULift.up (Discrete.mk m1))).hom ≫ t) ≫
            (V.toSchPseudofunctor.map f).toFunctor.map
              ((anatA ψ (ULift.up (Discrete.mk m1))).hom ≫
                ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
                (anatR ψ (ULift.up (Discrete.mk m2))).inv)) hfactor).symm
          simp only [Functor.map_comp]
          rw (config := { transparency := .default }) [Category.assoc]
          exact rfl
    exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))
/-- An isomorphism in the target stack between the values at `m1` and `m2` of two
maps from scheme stacks induces an isomorphism of strong transformations between
the composites from any scheme stack `S` through `m1` and `m2`, with components
given by restriction of the isomorphism along maps to `S` conjugated by the
naturalities of the two maps. Step of `cartesian_chart_lift_residue_comparison`. -/
theorem schemeStackMap_comp_iso_of_point_iso {UW T0 : Scheme.{u}} {V : StackInGroupoids.{u}}
    (A : StackInGroupoids.Hom (schemeStack UW) V)
    (rV : StackInGroupoids.Hom (schemeStack T0) V)
    {S : Scheme.{u}} (m1 : S ⟶ UW) (m2 : S ⟶ T0)
    (e : (A.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m1)) ≅
      (rV.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk m2))) :
    ∃ eIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := V.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap m1).vcomp A) ((HodgeAtoms.schemeStackMap m2).vcomp rV),
      (∀ (b : Scheme.{u}) (ψ : b ⟶ S),
        (eIso.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk ψ)) =
          ((Cat.Hom.toNatIso (A.naturality ψ.op.toLoc)).app
              (ULift.up (Discrete.mk m1))).hom ≫
            ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).hom ≫
            ((Cat.Hom.toNatIso (rV.naturality ψ.op.toLoc)).app
              (ULift.up (Discrete.mk m2))).inv) ∧
      (∀ (b : Scheme.{u}) (ψ : b ⟶ S),
        (eIso.inv.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk ψ)) =
          ((Cat.Hom.toNatIso (rV.naturality ψ.op.toLoc)).app
              (ULift.up (Discrete.mk m2))).hom ≫
            ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).inv ≫
            ((Cat.Hom.toNatIso (A.naturality ψ.op.toLoc)).app
              (ULift.up (Discrete.mk m1))).inv) := by
  let anatA : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack UW).toSchPseudofunctor.obj ⟨op c⟩),
      (A.app ⟨op b⟩).toFunctor.obj
          (((schemeStack UW).toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj u) ≅
        (V.toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj
          ((A.app ⟨op c⟩).toFunctor.obj u) :=
    fun χ u => (Cat.Hom.toNatIso (A.naturality χ.op.toLoc)).app u
  let anatR : ∀ {b c : Scheme.{u}} (χ : b ⟶ c)
      (u : (schemeStack T0).toSchPseudofunctor.obj ⟨op c⟩),
      (rV.app ⟨op b⟩).toFunctor.obj
          (((schemeStack T0).toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj u) ≅
        (V.toSchPseudofunctor.map χ.op.toLoc).toFunctor.obj
          ((rV.app ⟨op c⟩).toFunctor.obj u) :=
    fun χ u => (Cat.Hom.toNatIso (rV.naturality χ.op.toLoc)).app u
  let compIso : ∀ (b : Scheme.{u}) (ψ : b ⟶ S),
      (((HodgeAtoms.schemeStackMap m1).vcomp A).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ψ)) ≅
        (((HodgeAtoms.schemeStackMap m2).vcomp rV).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ψ)) :=
    fun b ψ => anatA ψ (ULift.up (Discrete.mk m1)) ≪≫
      ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e) ≪≫
        (anatR ψ (ULift.up (Discrete.mk m2))).symm
  let appIso : ∀ b : Scheme.{u},
      ((HodgeAtoms.schemeStackMap m1).vcomp A).app ⟨op b⟩ ≅
        ((HodgeAtoms.schemeStackMap m2).vcomp rV).app ⟨op b⟩ :=
    fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => compIso b x.down.as)
      (fun {x y} φ => by
        obtain ⟨⟨ψ⟩⟩ := x
        obtain ⟨⟨ψ'⟩⟩ := y
        have hψ : ψ = ψ' := hom_eq (yoneda.obj S) φ
        subst hψ
        rw [Subsingleton.elim (α := ULift.up.{u + 1} (Discrete.mk ψ) ⟶
            ULift.up.{u + 1} (Discrete.mk ψ))
          φ (𝟙 _)]
        rw (config := { transparency := .default }) [CategoryTheory.Functor.map_id,
          Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]))
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => appIso a.as.unop) ?_, ?_, ?_⟩
  · intro a b f
    exact schemeStackMap_comp_iso_naturality A rV m1 m2 e anatA anatR
      (fun χ u => rfl) (fun χ u => rfl) compIso appIso
      (fun b ψ => rfl) (fun b ψ => rfl) f
  · intro b ψ
    exact rfl
  · intro b ψ
    show ((appIso b).inv).toNatTrans.app (ULift.up (Discrete.mk ψ)) =
      ((Cat.Hom.toNatIso (rV.naturality ψ.op.toLoc)).app
          (ULift.up (Discrete.mk m2))).hom ≫
        ((V.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e).inv ≫
        ((Cat.Hom.toNatIso (A.naturality ψ.op.toLoc)).app
          (ULift.up (Discrete.mk m1))).inv
    exact Category.assoc _ _ _

end HodgeAtoms.Stack
