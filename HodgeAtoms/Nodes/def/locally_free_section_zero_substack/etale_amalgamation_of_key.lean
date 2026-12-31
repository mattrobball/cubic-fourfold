module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}}

/-- A compatible family over a pulled-back étale covering sieve amalgamates to the section
assembled from its pointwise values at scheme points, once those pointwise values are
characterised by amalgamation over the scheme-chart lifts at every scheme point. -/
@[blueprint "etale_amalgamation_of_key"]
theorem etaleAmalgamation_of_key
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    {V W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ V) (R : Presieve V)
    {ι : Type (u + 1)} {Q : ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (g : ∀ i, Q i ⟶ W) (hg : ∀ i, IsEtaleSpaceHom (g i).φ)
    (hmem : ∀ i, ((Sieve.generate R).pullback f).arrows (g i))
    (x : Presieve.FamilyOfElements
      ((stackFiniteLocallyFree_etalePresheaf M).presheaf ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1})
      ((Sieve.generate R).pullback f).arrows)
    (hx : x.Compatible)
    (tval : ∀ j : W.V.obj.Elements,
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
        (op (etaleElemToCoGroth W j)))
    (htval : ∀ (j : W.V.obj.Elements),
      (∀ (i : ι) (j' : (Q i).V.obj.Elements)
        (e : j ⟶ (NatTrans.mapElements (g i).φ.hom).obj j'),
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e).op (tval j) =
            (x (g i) (hmem i)).1 j') ∧
      (∀ t', (∀ (i : ι) (j' : (Q i).V.obj.Elements)
        (e : j ⟶ (NatTrans.mapElements (g i).φ.hom).obj j'),
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e).op t' =
            (x (g i) (hmem i)).1 j') → t' = tval j))
    (htcompat : ∀ {j j' : W.V.obj.Elements} (u : j ⟶ j'),
      (etaleSectionsFunctor M W).map u (tval j) = tval j')
    {Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (k : Z ⟶ W)
    (hk : ((Sieve.generate R).pullback f).arrows k) :
    ((stackFiniteLocallyFree_etalePresheaf M).presheaf ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1}).map k.op
      ⟨fun j => tval j, htcompat⟩ = x k hk := by
  have siteHom_isIso : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : W ⟶ U) (j : W.V.obj.Elements), IsIso (etaleSiteHomToCoGroth f j) := by
    intro W U f j
    haveI : IsIso (etaleSiteHomToCoGroth f j).base := by
      show IsIso (𝟙 j.1.unop)
      infer_instance
    haveI : IsIso (etaleSiteHomToCoGroth f j).fiber := by
      show IsIso ((f.α j.1 j.2).hom ≫
        (Y.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _)
      infer_instance
    exact coGrothendieck_hom_isIso_of_components _
  have hcast_site : ∀ {U W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : U ⟶ W') {y₁ y₂ : U.V.obj.Elements} (h : y₁ = y₂),
      eqToHom (congrArg (etaleElemToCoGroth U) h) ≫ etaleSiteHomToCoGroth f y₂ =
        etaleSiteHomToCoGroth f y₁ ≫
          eqToHom (congrArg (etaleElemToCoGroth W')
            (congrArg (NatTrans.mapElements f.φ.hom).obj h)) := by
    intro U W' f y₁ y₂ h
    subst h
    simp
  have eqToHom_self : ∀ {X : Schemeᵒᵖ} (h : X = X), eqToHom h = 𝟙 X := by
    intro X h
    cases h
    rfl
  have hcast_elem : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {y₁ y₂ : U.V.obj.Elements} (h : y₁ = y₂) {j : U.V.obj.Elements}
      (e : j ⟶ y₂) (e' : j ⟶ y₁),
      e.hom = e'.hom ≫ eqToHom (congrArg CategoryTheory.Functor.Elements.obj h) →
      eqToHom (congrArg (etaleElemToCoGroth U) h) ≫ etaleElemHomToCoGroth U e =
        etaleElemHomToCoGroth U e' := by
    intro U y₁ y₂ h j e e' he
    subst h
    have hee : e = e' := by
      obtain ⟨eh, ep⟩ := e
      obtain ⟨eh', ep'⟩ := e'
      have he2 : eh = eh' := by simpa using he
      subst he2
      rfl
    simp only [eqToHom_refl, CategoryTheory.Category.id_comp]
    rw [hee]
  have hcast_site_f : ∀ {P W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {f₁ f₂ : P ⟶ W'} (hf : f₁ = f₂) (pe : P.V.obj.Elements)
      {y₁ y₂ : W'.V.obj.Elements}
      (h₁ : y₁ = (NatTrans.mapElements f₁.φ.hom).obj pe)
      (h₂ : y₂ = (NatTrans.mapElements f₂.φ.hom).obj pe) (h : y₁ = y₂),
      etaleSiteHomToCoGroth f₁ pe ≫
          eqToHom (congrArg (etaleElemToCoGroth W') h₁.symm) ≫
          eqToHom (congrArg (etaleElemToCoGroth W') h) ≫
            eqToHom (congrArg (etaleElemToCoGroth W') h₂) =
        etaleSiteHomToCoGroth f₂ pe := by
    intro P W' f₁ f₂ hf pe y₁ y₂ h₁ h₂ h
    subst hf
    subst h₁
    subst h₂
    cases h
    simp
  have hcast_val : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (s : (stackFiniteLocallyFree_etalePresheaf M).presheaf.obj (op U))
      {y₁ y₂ : U.V.obj.Elements} (h : y₁ = y₂),
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (eqToHom (congrArg (etaleElemToCoGroth U) h)).op (s.1 y₂) = s.1 y₁ := by
    intro U s y₁ y₂ h
    subst h
    simp
    rfl
  apply Subtype.ext
  funext jz
  haveI := siteHom_isIso k jz
  set jW := (NatTrans.mapElements k.φ.hom).obj jz with hjW
  show (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
      (etaleSiteHomToCoGroth k jz).op (tval jW) = (x k hk).1 jz
  set t' := (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
    (CategoryTheory.inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz) with ht'def
  have ht'key : t' = tval jW := by
    refine (htval jW).2 t' ?_
    intro i j' e
    rw [ht'def]
    have hpt : (EtaleSiteHom.φ k).hom.app _ (Z.V.obj.map e.hom jz.2) =
        (EtaleSiteHom.φ (g i)).hom.app _ j'.2 := by
      have hnat := (EtaleSiteHom.φ k).hom.naturality_apply e.hom jz.2
      rw [hnat]
      exact e.map_val
    obtain ⟨P, a, b, p, hab, ha, hb⟩ := exists_etaleSite_overlap k (g i) (hg i)
      (Z.V.obj.map e.hom jz.2) j'.2 hpt
    set peElem : P.V.obj.Elements := Functor.elementsMk P.V.obj
      (((NatTrans.mapElements (g i).φ.hom).obj j').obj) p with hpeElem
    set jz' : Z.V.obj.Elements := (NatTrans.mapElements a.φ.hom).obj peElem with hjz'
    have hmb : (NatTrans.mapElements b.φ.hom).obj peElem = j' := by
      show Functor.elementsMk (Q i).V.obj peElem.obj (b.φ.hom.app _ p) =
        Functor.elementsMk (Q i).V.obj peElem.obj j'.val
      congr 1
    set eZ : jz ⟶ jz' := ⟨e.hom, ha.symm⟩ with heZ
    set e_b : jW ⟶ (NatTrans.mapElements (g i).φ.hom).obj
        ((NatTrans.mapElements b.φ.hom).obj peElem) :=
      ⟨e.hom, by
        show W.V.obj.map e.hom jW.val = (g i).φ.hom.app _ (b.φ.hom.app _ p)
        rw [hb]
        exact e.map_val⟩ with he_b
    have hw_point : (NatTrans.mapElements (b ≫ g i).φ.hom).obj peElem =
        (NatTrans.mapElements k.φ.hom).obj jz' := by
      show Functor.elementsMk W.V.obj peElem.obj ((b ≫ g i).φ.hom.app _ p) =
        Functor.elementsMk W.V.obj peElem.obj (k.φ.hom.app _ (a.φ.hom.app _ p))
      congr 1
      exact congrArg (fun f => f.φ.hom.app _ p) hab.symm
    have hcast_site_g := hcast_site (g i) hmb
    have hcast_elem_e : eqToHom (congrArg (etaleElemToCoGroth W)
        (congrArg (NatTrans.mapElements (g i).φ.hom).obj hmb)) ≫
        etaleElemHomToCoGroth W e = etaleElemHomToCoGroth W e_b :=
      hcast_elem (congrArg (NatTrans.mapElements (g i).φ.hom).obj hmb) e e_b (by
        have hself : eqToHom (congrArg CategoryTheory.Functor.Elements.obj
            (congrArg (NatTrans.mapElements (g i).φ.hom).obj hmb)) = 𝟙 _ := by
          apply eqToHom_self
        rw [hself]
        exact (CategoryTheory.Category.comp_id _).symm)
    have hcast_elem_w : eqToHom (congrArg (etaleElemToCoGroth W) hw_point) ≫
        etaleElemHomToCoGroth W ((NatTrans.mapElements k.φ.hom).map eZ) =
        etaleElemHomToCoGroth W e_b :=
      hcast_elem hw_point ((NatTrans.mapElements k.φ.hom).map eZ) e_b (by
        have hself : eqToHom (congrArg CategoryTheory.Functor.Elements.obj
            hw_point) = 𝟙 _ := by
          apply eqToHom_self
        rw [hself]
        exact (CategoryTheory.Category.comp_id _).symm)
    have hcast_site_f' : etaleSiteHomToCoGroth (b ≫ g i) peElem ≫
        eqToHom (congrArg (etaleElemToCoGroth W) hw_point) =
        etaleSiteHomToCoGroth (a ≫ k) peElem := by
      have h := hcast_site_f hab.symm peElem
        (y₁ := (NatTrans.mapElements (b ≫ g i).φ.hom).obj peElem)
        (y₂ := (NatTrans.mapElements k.φ.hom).obj jz') rfl rfl hw_point
      simp at h
      exact h
    have hK : (etaleSiteHomToCoGroth b peElem ≫
        eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)) ≫
        ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
          inv (etaleSiteHomToCoGroth k jz)) =
        etaleSiteHomToCoGroth a peElem ≫ etaleElemHomToCoGroth Z eZ := by
      apply (CategoryTheory.cancel_mono (etaleSiteHomToCoGroth k jz)).mp
      calc ((etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)) ≫
            ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
              inv (etaleSiteHomToCoGroth k jz))) ≫ etaleSiteHomToCoGroth k jz
          = etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb) ≫
            etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e := by
            simp only [CategoryTheory.Category.assoc, IsIso.inv_hom_id,
              CategoryTheory.Category.comp_id]
        _ = etaleSiteHomToCoGroth b peElem ≫
            etaleSiteHomToCoGroth (g i) ((NatTrans.mapElements b.φ.hom).obj peElem) ≫
            etaleElemHomToCoGroth W e_b := by
            congr 1
            rw [← CategoryTheory.Category.assoc, hcast_site_g,
              CategoryTheory.Category.assoc, hcast_elem_e]
        _ = etaleSiteHomToCoGroth (b ≫ g i) peElem ≫ etaleElemHomToCoGroth W e_b := by
            rw [etaleSiteHomToCoGroth_comp]
            exact (CategoryTheory.Category.assoc _ _ _).symm
        _ = etaleSiteHomToCoGroth (b ≫ g i) peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth W) hw_point) ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements k.φ.hom).map eZ) := by
            exact congrArg (fun x => etaleSiteHomToCoGroth (b ≫ g i) peElem ≫ x)
              hcast_elem_w.symm
        _ = etaleSiteHomToCoGroth (a ≫ k) peElem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements k.φ.hom).map eZ) := by
            exact (CategoryTheory.Category.assoc _ _ _).symm.trans
              (congrArg (fun x => x ≫ etaleElemHomToCoGroth W
                ((NatTrans.mapElements k.φ.hom).map eZ)) hcast_site_f')
        _ = etaleSiteHomToCoGroth a peElem ≫ etaleSiteHomToCoGroth k jz' ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements k.φ.hom).map eZ) := by
            rw [etaleSiteHomToCoGroth_comp]
            exact CategoryTheory.Category.assoc _ _ _
        _ = (etaleSiteHomToCoGroth a peElem ≫ etaleElemHomToCoGroth Z eZ) ≫
            etaleSiteHomToCoGroth k jz := by
            rw [← etaleSiteHomToCoGroth_naturality, ← CategoryTheory.Category.assoc]
    have hsec : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (etaleElemHomToCoGroth Z eZ).op ((x k hk).1 jz) = (x k hk).1 jz' :=
      (x k hk).2 eZ
    have hxp : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (etaleSiteHomToCoGroth a peElem).op ((x k hk).1 jz') =
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (etaleSiteHomToCoGroth b peElem).op
          ((x (g i) (hmem i)).1 ((NatTrans.mapElements b.φ.hom).obj peElem)) :=
      congrArg (fun s => s.1 peElem) (hx a b hk (hmem i) hab)
    have htransport : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (etaleSiteHomToCoGroth b peElem ≫
          eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
        ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
            inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz)) =
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (etaleSiteHomToCoGroth b peElem ≫
          eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
          ((x (g i) (hmem i)).1 j') := by
      calc (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth b peElem ≫
              eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
            ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
              ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
                inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz))
          = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            ((etaleSiteHomToCoGroth b peElem ≫
              eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)) ≫
            ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
              inv (etaleSiteHomToCoGroth k jz))).op ((x k hk).1 jz) := by
            exact (CategoryTheory.comp_apply _ _ _).symm.trans
              (congrArg (fun f : (M.val.presheaf ⋙
                    CategoryTheory.forget AddCommGrpCat.{u}).obj
                  (op (etaleElemToCoGroth Z jz)) ⟶
                (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
                  (op (etaleElemToCoGroth P peElem)) =>
                (ConcreteCategory.hom f) ((x k hk).1 jz))
                (by rw [← CategoryTheory.Functor.map_comp,
                  ← CategoryTheory.op_comp]))
        _ = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth a peElem ≫ etaleElemHomToCoGroth Z eZ).op
            ((x k hk).1 jz) := by
            rw [hK]
        _ = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth a peElem).op
            ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
              (etaleElemHomToCoGroth Z eZ).op ((x k hk).1 jz)) := by
            rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
            exact CategoryTheory.comp_apply _ _ _
        _ = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth a peElem).op ((x k hk).1 jz') := by
            rw [hsec]
        _ = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth b peElem).op
            ((x (g i) (hmem i)).1 ((NatTrans.mapElements b.φ.hom).obj peElem)) :=
            hxp
        _ = (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
            (etaleSiteHomToCoGroth b peElem ≫
              eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
            ((x (g i) (hmem i)).1 j') := by
            rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
            exact ((CategoryTheory.comp_apply _ _ _).trans
              (congrArg (fun v => (M.val.presheaf ⋙
                  CategoryTheory.forget AddCommGrpCat.{u}).map
                (etaleSiteHomToCoGroth b peElem).op v)
                (hcast_val (x (g i) (hmem i)) hmb))).symm
    haveI : IsIso (etaleSiteHomToCoGroth b peElem ≫
        eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)) := by
      haveI := siteHom_isIso b peElem
      infer_instance
    have hinv_u : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op ≫
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (inv (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb))).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp,
        IsIso.inv_hom_id, CategoryTheory.op_id, CategoryTheory.Functor.map_id]
    have h2 := congrArg
      (fun v => (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        (inv (etaleSiteHomToCoGroth b peElem ≫
          eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb))).op v) htransport
    have e1 : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (inv (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb))).op
        ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
        ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
            inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz))) =
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
        ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
          inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz) :=
      (CategoryTheory.comp_apply _ _ _).symm.trans
        ((congrArg (fun f : (M.val.presheaf ⋙
              CategoryTheory.forget AddCommGrpCat.{u}).obj
            (op (etaleElemToCoGroth (Q i) j')) ⟶
          (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
            (op (etaleElemToCoGroth (Q i) j')) =>
          (ConcreteCategory.hom f)
            ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
              ((etaleSiteHomToCoGroth (g i) j' ≫ etaleElemHomToCoGroth W e) ≫
                inv (etaleSiteHomToCoGroth k jz)).op ((x k hk).1 jz))) hinv_u).trans rfl)
    have e2 : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (inv (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb))).op
        ((M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth b peElem ≫
            eqToHom (congrArg (etaleElemToCoGroth (Q i)) hmb)).op
          ((x (g i) (hmem i)).1 j')) =
      (x (g i) (hmem i)).1 j' :=
      (CategoryTheory.comp_apply _ _ _).symm.trans
        ((congrArg (fun f : (M.val.presheaf ⋙
              CategoryTheory.forget AddCommGrpCat.{u}).obj
            (op (etaleElemToCoGroth (Q i) j')) ⟶
          (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
            (op (etaleElemToCoGroth (Q i) j')) =>
          (ConcreteCategory.hom f) ((x (g i) (hmem i)).1 j')) hinv_u).trans rfl)
    rw [e1, e2] at h2
    exact (CategoryTheory.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : (M.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat.{u}).obj
          (op (etaleElemToCoGroth Z jz)) ⟶
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
          (op (etaleElemToCoGroth (Q i) j')) =>
        (ConcreteCategory.hom f) ((x k hk).1 jz))
        (by rw [← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.op_comp])).trans h2)
  have hinv : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
      (etaleSiteHomToCoGroth k jz).op t' = (x k hk).1 jz := by
    have hmap : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (inv (etaleSiteHomToCoGroth k jz)).op ≫
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).map
          (etaleSiteHomToCoGroth k jz).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp,
        IsIso.hom_inv_id, CategoryTheory.op_id, CategoryTheory.Functor.map_id]
    rw [ht'def]
    exact (CategoryTheory.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : (M.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat.{u}).obj
          (op (etaleElemToCoGroth Z jz)) ⟶
        (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj
          (op (etaleElemToCoGroth Z jz)) =>
        (ConcreteCategory.hom f) ((x k hk).1 jz)) hmap).trans rfl)
  rw [← ht'key]
  exact hinv

end HodgeAtoms.Stack
