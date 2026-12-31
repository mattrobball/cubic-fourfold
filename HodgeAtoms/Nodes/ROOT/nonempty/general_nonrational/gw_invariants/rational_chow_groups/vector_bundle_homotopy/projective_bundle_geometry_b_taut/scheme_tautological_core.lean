module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.EqToHom

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Rewriting the raw `MonoidalClosed.pre` form of a dualized quotient into the
`FiniteLocallyFreeSheaf.dualFunctor` form, over abstract schemes `T, P`. -/
theorem incl_eq_dual_core {T P : Scheme.{u}} (π : P ⟶ T) (E : FiniteLocallyFreeSheaf T)
    (O1 : InvertibleSheaf P)
    (q : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj) :
    let O1f : FiniteLocallyFreeSheaf P := (InvertibleSheaf.toFiniteLocallyFree P).obj O1
    let Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1f :=
      ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ q)
    eqToHom (InvertibleSheaf.dual_obj O1) ≫
      (MonoidalClosed.pre q).app (𝟙_ P.Modules) ≫
      eqToHom (congrArg (fun M : P.Modules => SheafOfModules.dual.{u} M)
        (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm) ≫
      (MonoidalClosed.pre (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.hom).app (𝟙_ P.Modules) ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) =
    eqToHom (InvertibleSheaf.dual_obj O1) ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map Q.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.op ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) := by
  intro O1f Q
  have hQ : (FiniteLocallyFreeSheaf.dualFunctor.map Q.op).hom =
      (MonoidalClosed.pre q).app (𝟙_ P.Modules) ≫
        eqToHom (congrArg (fun M : P.Modules => SheafOfModules.dual.{u} M)
          (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm) := by
    rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    change (MonoidalClosed.pre (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ q)).app
        (𝟙_ P.Modules) = _
    rw [MonoidalClosed.pre_map, NatTrans.comp_app, MonoidalClosed.pre_eqToHom_app]
  have hcomp :
      (FiniteLocallyFreeSheaf.dualFunctor.map Q.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.op ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv).hom =
      (FiniteLocallyFreeSheaf.dualFunctor.map Q.op).hom ≫
        (MonoidalClosed.pre (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.hom).app (𝟙_ P.Modules) ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv.hom := rfl
  rw [hcomp, hQ]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the dual of an epimorphism between finite locally free sheaves is injective on
global sections. -/
theorem mono_pullback_dual_app_injective {P S : Scheme.{u}} (s : S ⟶ P)
    {A B : FiniteLocallyFreeSheaf P} (q : A ⟶ B) [Epi q.hom]
    {X Y : P.Modules} (e₁ : X ≅ B.dual.obj) (e₂ : A.dual.obj ≅ Y) :
    Function.Injective
      (((Scheme.Modules.pullback s).map
        (e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ e₂.hom)).val.app (op ⊤)) := by
  have : (Scheme.Modules.pullback s).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction s)
  have : Epi ((Scheme.Modules.pullback s).map q.hom) :=
    (Scheme.Modules.pullback s).map_epi q.hom
  have : Epi ((FiniteLocallyFreeSheaf.pullback s).map q).hom := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    infer_instance
  have hmono_d : Mono (FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback s).map q).op).hom := by
    rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    exact MonoidalClosed.mono_pre_app ((FiniteLocallyFreeSheaf.pullback s).map q).hom (𝟙_ S.Modules)
  have hIsoB : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso s B).hom.hom :=
    ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso s B)).isIso_hom
  have hIsoA : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso s A).inv.hom :=
    ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso s A)).isIso_inv
  have hpb_flf : (FiniteLocallyFreeSheaf.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map q.op) =
      (FiniteLocallyFreeSheaf.pullbackDualIso s B).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := .op ((FiniteLocallyFreeSheaf.pullback s).obj B))
          (Y := .op ((FiniteLocallyFreeSheaf.pullback s).obj A))
          ((FiniteLocallyFreeSheaf.pullback s).map q).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s A).inv := by
    have h := congrArg (· ≫ (FiniteLocallyFreeSheaf.pullbackDualIso s A).inv)
      (FiniteLocallyFreeSheaf.pullbackDualIso_naturality s q)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at h
    exact h
  have hpb : ((FiniteLocallyFreeSheaf.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map q.op)).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso s B).hom.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map q).op).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s A).inv.hom :=
    congrArg (fun f => f.hom) hpb_flf
  have hmono_pb : Mono ((FiniteLocallyFreeSheaf.pullback s).map
      (FiniteLocallyFreeSheaf.dualFunctor.map q.op)).hom := by
    rw [hpb]
    have : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso s B).hom.hom := hIsoB
    have : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso s A).inv.hom := hIsoA
    have : Mono (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback s).map q).op).hom := hmono_d
    exact mono_comp _ _
  have hmono_sch : Mono ((Scheme.Modules.pullback s).map
      (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom) := by
    have heq : (Scheme.Modules.pullback s).map (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s B.dual).symm ≫
        ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.dualFunctor.map q.op)).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s A.dual) := by
      rw [FiniteLocallyFreeSheaf.pullback_map_hom]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp]
    rw [heq]
    have : Mono ((FiniteLocallyFreeSheaf.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map q.op)).hom := hmono_pb
    exact mono_comp _ _
  have hmono_full : Mono ((Scheme.Modules.pullback s).map
      (e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ e₂.hom)) := by
    rw [Functor.map_comp, Functor.map_comp]
    have : Mono ((Scheme.Modules.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom) := hmono_sch
    exact mono_comp _ _
  have : (SheafOfModules.forget S.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction
      (PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj))
  have : Mono ((Scheme.Modules.pullback s).map
      (e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ e₂.hom)) := hmono_full
  have hmono_val : Mono ((SheafOfModules.forget S.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).map
      ((Scheme.Modules.pullback s).map
        (e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ e₂.hom))) :=
    (SheafOfModules.forget S.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).map_mono _
  have hinj := @PresheafOfModules.injective_of_mono _ _ _ _ _ _ hmono_val (op (⊤ : S.Opens))
  intro x y hxy
  exact hinj hxy

/-- Abstract pullback of a base-change compatibility square along sections `s'` and `s' ≫ k`. -/
theorem section_pullback_core
    {T P P' : Scheme.{u}} (π : P ⟶ T) (π' : P' ⟶ T) (k : P' ⟶ P) (hπ : k ≫ π = π')
    (s' : T ⟶ P') (hs' : s' ≫ π' = 𝟙 T) (hs : (s' ≫ k) ≫ π = 𝟙 T)
    (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (L : FiniteLocallyFreeSheaf P) (L' : FiniteLocallyFreeSheaf P')
    (bc : (FiniteLocallyFreeSheaf.pullback k).obj L ≅ L')
    (i : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (i' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (hbc : bc.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L) ≫
        (Scheme.Modules.pullback k).map i ≫
        (Scheme.Modules.pullbackComp k π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hπ).hom.app E.obj =
      i' ≫ (Scheme.Modules.pullback π').map θ.hom.hom) :
    let η : (FiniteLocallyFreeSheaf.pullback (s' ≫ k)).obj L ≅
        (FiniteLocallyFreeSheaf.pullback s').obj L' :=
      (FiniteLocallyFreeSheaf.pullbackComp s' k).symm.app L ≪≫
        (FiniteLocallyFreeSheaf.pullback s').mapIso bc
    η.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s' ≫ k) L) ≫
      (Scheme.Modules.pullback (s' ≫ k)).map i ≫
      (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj =
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
      (Scheme.Modules.pullback s').map i' ≫
      (Scheme.Modules.pullbackComp s' π').hom.app E'.obj ≫
      (Scheme.Modules.pullbackCongr hs').hom.app E'.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E'.obj ≫
      θ.hom.hom := by
  subst hπ
  intro η
  have hpb := congrArg (Scheme.Modules.pullback s').map hbc
  simp only [Functor.map_comp] at hpb
  have hnat_comp : (Scheme.Modules.pullbackComp s' k).hom.app L.obj ≫
        (Scheme.Modules.pullback (s' ≫ k)).map i =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback k).map i) ≫
        (Scheme.Modules.pullbackComp s' k).hom.app ((Scheme.Modules.pullback π).obj E.obj) :=
    ((Scheme.Modules.pullbackComp s' k).hom.naturality i).symm
  have hassoc :
      (Scheme.Modules.pullbackComp s' k).hom.app ((Scheme.Modules.pullback π).obj E.obj) ≫
        (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs).hom.app E.obj =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp k π).hom.app E.obj) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr rfl).hom.app E.obj) ≫
        (Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs').hom.app E.obj := by
    have h1 := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
      s' k π E.obj
    have hcongr_id : (Scheme.Modules.pullbackCongr (rfl : k ≫ π = k ≫ π)).hom.app E.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hcongr_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc _ ((Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E.obj), h1]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans,
      Category.assoc]
  have hnatθ :
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback (k ≫ π)).map θ.hom.hom) ≫
        (Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs').hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj =
      (Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr hs').hom.app E'.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E'.obj ≫
        θ.hom.hom := by
    have h := (Scheme.Modules.pullbackCompIsoId hs').hom.naturality θ.hom.hom
    simpa only [Scheme.Modules.pullbackCompIsoId_hom_app, Functor.comp_map, Functor.id_map,
      Category.assoc] using h
  have hηinv : η.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s' ≫ k) L) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
        (Scheme.Modules.pullback s').map
          (bc.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L)) ≫
        (Scheme.Modules.pullbackComp s' k).hom.app L.obj := by
    have hsym : ((FiniteLocallyFreeSheaf.pullbackComp s' k).symm.app L).inv =
        (FiniteLocallyFreeSheaf.pullbackComp s' k).hom.app L := rfl
    simp only [η, Iso.trans_inv, Functor.mapIso_inv,
      ObjectProperty.FullSubcategory.comp_hom, hsym, FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  calc η.inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s' ≫ k) L) ≫
          (Scheme.Modules.pullback (s' ≫ k)).map i ≫
          (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj
      = (η.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s' ≫ k) L)) ≫
          (Scheme.Modules.pullback (s' ≫ k)).map i ≫
          (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj := by
          simp only [Category.assoc]
    _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
          (Scheme.Modules.pullback s').map
            (bc.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L)) ≫
          ((Scheme.Modules.pullbackComp s' k).hom.app L.obj ≫
            (Scheme.Modules.pullback (s' ≫ k)).map i) ≫
          (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj := by
          rw [hηinv]
          simp only [Category.assoc]
    _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
          (Scheme.Modules.pullback s').map
            (bc.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L)) ≫
          (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback k).map i) ≫
          ((Scheme.Modules.pullbackComp s' k).hom.app ((Scheme.Modules.pullback π).obj E.obj) ≫
            (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
            (Scheme.Modules.pullbackCongr hs).hom.app E.obj) ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj := by
          rw [hnat_comp]
          simp only [Category.assoc]
    _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
          ((Scheme.Modules.pullback s').map bc.inv.hom ≫
            (Scheme.Modules.pullback s').map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L)) ≫
            (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback k).map i) ≫
            (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp k π).hom.app E.obj) ≫
            (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr rfl).hom.app E.obj)) ≫
          (Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs').hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj := by
          rw [hassoc, Functor.map_comp]
          simp only [Category.assoc]
    _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
          (Scheme.Modules.pullback s').map i' ≫
          ((Scheme.Modules.pullback s').map ((Scheme.Modules.pullback (k ≫ π)).map θ.hom.hom) ≫
            (Scheme.Modules.pullbackComp s' (k ≫ π)).hom.app E.obj ≫
            (Scheme.Modules.pullbackCongr hs').hom.app E.obj ≫
            (Scheme.Modules.pullbackId T).hom.app E.obj) := by
          rw [hpb]
          simp only [Category.assoc]
    _ = _ := by
          rw [hnatθ]

/-- Finite-locally-free form of `section_pullback_core`: the compatibility hypothesis is the
base-change square at `𝟙 T` concluded by `schemeTautologicalIncl_baseChange`, with a free
`hsq : k ≫ π = π' ≫ 𝟙 T` and the comparison `e` tied to `θ` by `he`. -/
theorem section_pullback_core_flf
    {T P P' : Scheme.{u}} (π : P ⟶ T) (π' : P' ⟶ T) (k : P' ⟶ P)
    (hsq : k ≫ π = π' ≫ 𝟙 T)
    (s' : T ⟶ P') (hs' : s' ≫ π' = 𝟙 T) (hs : (s' ≫ k) ≫ π = 𝟙 T)
    (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (e : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E')
    (he : e.hom = ((FiniteLocallyFreeSheaf.pullbackId T).app E).hom ≫ θ.symm.hom)
    (L : FiniteLocallyFreeSheaf P) (L' : FiniteLocallyFreeSheaf P')
    (bc : (FiniteLocallyFreeSheaf.pullback k).obj L ≅ L')
    (iE : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (iE' : L' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E')
    (hbc : bc.hom ≫ iE' =
      (FiniteLocallyFreeSheaf.pullback k).map iE ≫
        (FiniteLocallyFreeSheaf.pullbackComp k π).hom.app E ≫
        eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) hsq) ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback π').map e.hom) :
    let η : (FiniteLocallyFreeSheaf.pullback (s' ≫ k)).obj L ≅
        (FiniteLocallyFreeSheaf.pullback s').obj L' :=
      (FiniteLocallyFreeSheaf.pullbackComp s' k).symm.app L ≪≫
        (FiniteLocallyFreeSheaf.pullback s').mapIso bc
    η.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s' ≫ k) L) ≫
      (Scheme.Modules.pullback (s' ≫ k)).map
        (iE.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≫
      (Scheme.Modules.pullbackComp (s' ≫ k) π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj =
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' L') ≫
      (Scheme.Modules.pullback s').map
        (iE'.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E')) ≫
      (Scheme.Modules.pullbackComp s' π').hom.app E'.obj ≫
      (Scheme.Modules.pullbackCongr hs').hom.app E'.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E'.obj ≫
      θ.hom.hom := by
    have hbc' : bc.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k L) ≫
          (Scheme.Modules.pullback k).map
            (iE.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≫
          (Scheme.Modules.pullbackComp k π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr (hsq.trans (Category.comp_id π'))).hom.app E.obj =
        (iE'.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E')) ≫
          (Scheme.Modules.pullback π').map θ.hom.hom := by
      have htailFLF : (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).app E).hom =
          eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
            (Category.comp_id π')) := by
        have htail : (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
              (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) =
            (Scheme.Modules.pullbackCongr (Category.comp_id π')).hom.app E.obj := by
          rw [← Scheme.Modules.pullbackComp_id_hom]
          simp [Category.assoc]
        have hcongrId : (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
              (Category.comp_id π'))).hom =
            eqToHom (congrArg (fun X => X.obj)
              (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) (Category.comp_id π'))) :=
          eqToHom_map ((Scheme.Modules.isFiniteLocallyFree P').ι)
            (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) (Category.comp_id π'))
        have hcongrApp : (Scheme.Modules.pullbackCongr (Category.comp_id π')).hom.app E.obj =
            eqToHom (congrArg (fun m => (Scheme.Modules.pullback m).obj E.obj)
              (Category.comp_id π')) := rfl
        apply ObjectProperty.hom_ext
        simp only [ObjectProperty.FullSubcategory.comp_hom,
          FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
          FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Iso.app_hom, Functor.map_comp, eqToHom_map,
          Category.assoc, eqToHom_trans_assoc, TauCeti.eqToHom_self_comp]
        change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (π' ≫ 𝟙 T) E) ≫
            (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
              (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E).symm =
          (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
            (Category.comp_id π'))).hom
        rw [← Category.assoc ((Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj)
            ((Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj))
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E).symm), htail, hcongrApp, hcongrId]
        simp only [eqToHom_trans]
      have htail4 : ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).hom ≫
            ((FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).app E).hom).hom ≫
            ((FiniteLocallyFreeSheaf.pullback π').map θ.symm.hom).hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E') ≫
            (Scheme.Modules.pullback π').map θ.hom.hom =
          (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
              (Category.comp_id π'))).hom ≫
            ((FiniteLocallyFreeSheaf.pullback π').map θ.symm.hom).hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E') ≫
            (Scheme.Modules.pullback π').map θ.hom.hom := by
        rw [← Category.assoc ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).hom
            (((FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).app E).hom).hom)
            (((FiniteLocallyFreeSheaf.pullback π').map θ.symm.hom).hom ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E') ≫
              (Scheme.Modules.pullback π').map θ.hom.hom),
          show ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).hom ≫
              ((FiniteLocallyFreeSheaf.pullback π').map
                ((FiniteLocallyFreeSheaf.pullbackId T).app E).hom).hom =
            (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
              (Category.comp_id π'))).hom from congrArg (fun f => f.hom) htailFLF]
      have hmod := congrArg (fun f => f.hom) hbc
      simp only [ObjectProperty.FullSubcategory.comp_hom] at hmod
      have h1 : bc.inv.hom ≫ (bc.hom.hom ≫ iE'.hom) = iE'.hom := by
        simp [← Category.assoc]
      rw [hmod] at h1
      rw [← h1, he]
      simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      rw [htail4]
      have hcongr : (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
            hsq)).hom =
          eqToHom (congrArg (fun X => X.obj)
            (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) hsq)) :=
        eqToHom_map ((Scheme.Modules.isFiniteLocallyFree P').ι)
          (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) hsq)
      have hcongrId : (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E)
            (Category.comp_id π'))).hom =
          eqToHom (congrArg (fun X => X.obj)
            (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) (Category.comp_id π'))) :=
        eqToHom_map ((Scheme.Modules.isFiniteLocallyFree P').ι)
          (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj E) (Category.comp_id π'))
      have hcongrApp : ∀ (h : k ≫ π = π'),
          (Scheme.Modules.pullbackCongr h).hom.app E.obj =
            eqToHom (congrArg (fun m => (Scheme.Modules.pullback m).obj E.obj) h) := by
        intro h
        simp [Scheme.Modules.pullbackCongr]
      simp only [FiniteLocallyFreeSheaf.pullback_map_hom,
        FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Functor.map_comp,
        Category.assoc, eqToHom_trans_assoc, eqToHom_map, TauCeti.eqToHom_self_comp, hcongr, hcongrId,
        hcongrApp (hsq.trans (Category.comp_id π'))]
      simp [← Functor.map_comp, eqToHom_trans]
    exact section_pullback_core π π' k (hsq.trans (Category.comp_id π')) s' hs' hs E E' θ L L' bc
      (iE.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E))
      (iE'.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E')) hbc'

/-- Abstract injectivity on global sections for the pullback of a dualized epimorphism in the
explicit raw `MonoidalClosed.pre` form of `schemeTautologicalIncl`. -/
theorem incl_pullback_app_injective_core
    {T P S : Scheme.{u}} (π : P ⟶ T) (s : S ⟶ P)
    (E : FiniteLocallyFreeSheaf T) (O1 : InvertibleSheaf P)
    (q : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj) [Epi q]
    (i : O1.dual.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (hi : i = eqToHom (InvertibleSheaf.dual_obj O1) ≫
      (MonoidalClosed.pre q).app (𝟙_ P.Modules) ≫
      eqToHom (congrArg (fun M : P.Modules => SheafOfModules.dual.{u} M)
        (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm) ≫
      (MonoidalClosed.pre (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.hom).app (𝟙_ P.Modules) ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) :
    Function.Injective (((Scheme.Modules.pullback s).map i).val.app (op ⊤)) := by
  let O1f : FiniteLocallyFreeSheaf P := (InvertibleSheaf.toFiniteLocallyFree P).obj O1
  let Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1f :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ q)
  have : Epi Q.hom := by
    change Epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ q)
    infer_instance
  let e₁ : O1.dual.obj ≅ O1f.dual.obj := eqToIso (InvertibleSheaf.dual_obj O1)
  let e₂ : ((FiniteLocallyFreeSheaf.pullback π).obj E.dual).dual.obj ≅
      (Scheme.Modules.pullback π).obj E.obj :=
    (Scheme.Modules.isFiniteLocallyFree P).ι.mapIso
      ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).symm) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E)
  have hi' : i = e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map Q.op).hom ≫ e₂.hom := by
    refine hi.trans ((incl_eq_dual_core π E O1 q).trans ?_)
    simp only [e₁, e₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.op_inv, ObjectProperty.ι_map, eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom,
      Category.assoc]
    rfl
  rw [hi']
  exact mono_pullback_dual_app_injective s Q e₁ e₂


end HodgeAtoms.Stack
