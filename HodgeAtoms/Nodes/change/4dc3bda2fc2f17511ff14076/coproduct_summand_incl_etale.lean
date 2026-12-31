module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_summand_incl_exists
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The summand inclusion morphism of iso-class presheaves induced by transport of
representatives is representable by etale morphisms of schemes: its base change along a
morphism from a scheme is the corresponding component of the coproduct, an open immersion. -/
@[blueprint "coproduct_summand_incl_etale"]
theorem coproductFibreSummandIncl_etale {X : StackInGroupoids.{u}} {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u}) {i : I}
    (qᵢ : (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) qᵢ)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (m : coproductFibreIsoPresheaf qᵢ t ⟶ coproductFibreIsoPresheaf qσ t)
    (hm : ∀ {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b),
      m.app b (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl) (coproductFibreRepObj r)) =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r))) :
    MorphismProperty.presheaf @Etale m := by
  classical
  haveI : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hIso_fst : ∀ {S T : Scheme.{u}} {Y : StackInGroupoids.{u}}
      {a : (schemeStack S).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {b : Scheme.{u}ᵒᵖ} {r₁ r₂ : coproductFibreRep a t b},
      Nonempty (coproductFibreRepObj r₁ ≅ coproductFibreRepObj r₂) → r₁.1 = r₂.1 := by
    intro S T Y a t b r₁ r₂ ⟨e⟩
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) e.hom.fst
    rw [coproductFibreRepObj_def, coproductFibreRepObj_def] at h
    simpa using h
  have hRepMap_fst : ∀ {S T : Scheme.{u}} {Y : StackInGroupoids.{u}}
      {a : (schemeStack S).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (r : coproductFibreRep a t b),
      (coproductFibreRepMap w r).1 = w.unop ≫ r.1 := by
    intro S T Y a t b b' w r
    obtain ⟨e⟩ := coproductFibreRepObj_map_iso w r
    have h1 : (coproductFibreRepMap w r).1 =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b'
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (coproductFibreRepObj r)).fst) := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) e.hom.fst
      simpa [coproductFibreRepObj_def] using h
    rw [h1, TauCeti.Stack.twoFiberProduct.map_obj_fst, coproductFibreRepObj_def]
    simp only [schemeStack_toSchPseudofunctor]
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj S)
      (f := w.toLoc)
      (M := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1, u, u, u + 1} (P := yoneda.obj S) b).symm r.1)).trans (by simp)
  have hRepMap_snd : ∀ {S T : Scheme.{u}} {Y : StackInGroupoids.{u}}
      {a : (schemeStack S).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor}
      {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (r : coproductFibreRep a t b),
      (coproductFibreRepMap w r).2.1 = w.unop ≫ r.2.1 := by
    intro S T Y a t b b' w r
    obtain ⟨e⟩ := coproductFibreRepObj_map_iso w r
    have h1 : (coproductFibreRepMap w r).2.1 =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b'
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (coproductFibreRepObj r)).snd) := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
      simpa [coproductFibreRepObj_def] using h
    rw [h1, TauCeti.Stack.twoFiberProduct.map_obj_snd, coproductFibreRepObj_def]
    simp only [schemeStack_toSchPseudofunctor]
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
      (f := w.toLoc)
      (M := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1, u, u, u + 1} (P := yoneda.obj T) b).symm r.2.1)).trans (by simp)
  let cell : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qᵢ t ≫
        schemeStackMap (Limits.Sigma.ι U i)) ≫ qσ ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qᵢ t ≫ t :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ η ≪≫ TauCeti.Stack.twoFiberProduct.iso qᵢ t
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} qᵢ t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qσ t :=
    TauCeti.Stack.twoFiberProduct.lift qσ t
      (TauCeti.Stack.twoFiberProduct.fst qᵢ t ≫ schemeStackMap (Limits.Sigma.ι U i))
      (TauCeti.Stack.twoFiberProduct.snd qᵢ t) cell
  have hΦhom : ∀ {b : Scheme.{u}ᵒᵖ}
      (k : CategoricalPullback (qᵢ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ((Φ.app ⟨b⟩).toFunctor.obj k).iso.hom =
        (η.hom.as.app ⟨b⟩).toNatTrans.app k.fst ≫ k.iso.hom := by
    intro b k
    change (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} qσ t
      (TauCeti.Stack.twoFiberProduct.fst qᵢ t ≫ schemeStackMap (Limits.Sigma.ι U i))
      (TauCeti.Stack.twoFiberProduct.snd qᵢ t) cell ⟨b⟩ k).hom = _
    simp [cell, TauCeti.Stack.twoFiberProduct.liftIso,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rfl
  have hΦobj : ∀ {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b),
      Nonempty (((Φ.app ⟨b⟩).toFunctor.obj (coproductFibreRepObj r)) ≅
        coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r)) := by
    intro b r
    simp only [coproductFibreSummandRep_def, coproductFibreRepObj_def]
    let c : CategoricalPullback (qᵢ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) b).symm r.1,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm r.2.1, r.2.2⟩
    let h := schemeStackMap_app_obj_point (Limits.Sigma.ι U i) (b := b) r.1
    let q := (qσ.app ⟨b⟩).toFunctor
    refine ⟨CategoricalPullback.mkIso (eqToIso h) (Iso.refl _) ?_⟩
    change q.map (eqToHom h) ≫ eqToHom (congrArg q.obj h).symm ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app c.fst).hom ≫
          c.iso.hom =
      (cell.hom.as.app ⟨b⟩).toNatTrans.app c ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
    erw [eqToHom_map q h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]
    simp [cell, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rfl
  have hm_inj : ∀ {b : Scheme.{u}ᵒᵖ} (y₁ y₂ : (coproductFibreIsoPresheaf qᵢ t).obj b),
      m.app b y₁ = m.app b y₂ → y₁ = y₂ := by
    intro b y₁ y₂ h
    let r₁ : coproductFibreRep qᵢ t b :=
      coproductFibreRepOfObj (coproductFibreObjOfIsoClass qᵢ t y₁)
    let r₂ : coproductFibreRep qᵢ t b :=
      coproductFibreRepOfObj (coproductFibreObjOfIsoClass qᵢ t y₂)
    have hr₁ : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
          (coproductFibreRepObj r₁) = y₁ := by
      obtain ⟨e⟩ := coproductFibreRepObj_ofObj_iso (coproductFibreObjOfIsoClass qᵢ t y₁)
      rw [(isoClass_eq_iff _ _ _).2 ⟨e⟩]
      exact isoClass_coproductFibreObjOfIsoClass qᵢ t y₁
    have hr₂ : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
          (coproductFibreRepObj r₂) = y₂ := by
      obtain ⟨e⟩ := coproductFibreRepObj_ofObj_iso (coproductFibreObjOfIsoClass qᵢ t y₂)
      rw [(isoClass_eq_iff _ _ _).2 ⟨e⟩]
      exact isoClass_coproductFibreObjOfIsoClass qᵢ t y₂
    have hclass : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r₁)) =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r₂)) := by
      have h1 := hm r₁
      have h2 := hm r₂
      rw [hr₁] at h1
      rw [hr₂] at h2
      rw [← h1, ← h2]
      exact h
    obtain ⟨eσ⟩ := (isoClass_eq_iff _ _ _).1 hclass
    obtain ⟨eΦ₁⟩ := hΦobj r₁
    obtain ⟨eΦ₂⟩ := hΦobj r₂
    let hΦiso : (Φ.app ⟨b⟩).toFunctor.obj (coproductFibreRepObj r₁) ≅
        (Φ.app ⟨b⟩).toFunctor.obj (coproductFibreRepObj r₂) :=
      eΦ₁ ≪≫ eσ ≪≫ eΦ₂.symm
    have hfst_ι : r₁.1 ≫ Limits.Sigma.ι U i = r₂.1 ≫ Limits.Sigma.ι U i := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (∐ U)) hΦiso.hom.fst
      have h1 : ∀ r : coproductFibreRep qᵢ t b,
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U)) b
            (((Φ.app ⟨b⟩).toFunctor.obj (coproductFibreRepObj r)).fst) =
            r.1 ≫ Limits.Sigma.ι U i := by
        intro r
        rw [coproductFibreRepObj_def]
        change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U)) b
          (((schemeStackMap (Limits.Sigma.ι U i)).app ⟨b⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) b).symm r.1)) = _
        rw [schemeStackMap_app_obj_point]
        simp
      rw [h1 r₁, h1 r₂] at h
      exact h
    have hfst : r₁.1 = r₂.1 := (cancel_mono (Limits.Sigma.ι U i)).mp hfst_ι
    have hfst_eq : (coproductFibreRepObj r₁).fst = (coproductFibreRepObj r₂).fst := by
      rw [coproductFibreRepObj_def, coproductFibreRepObj_def]
      exact congrArg (fun φ => (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (U i)) b).symm φ) hfst
    have hsub : ∀ {V : Scheme.{u}} {x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩}
        (f g : x ⟶ y), f = g := by
      intro V x y f g
      have hh : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
      exact hh f g
    have hΦfst_eq : hΦiso.hom.fst =
        ((schemeStackMap (Limits.Sigma.ι U i)).app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) :=
      hsub _ _
    have hΦfst_inv_eq : hΦiso.inv.fst =
        ((schemeStackMap (Limits.Sigma.ι U i)).app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) :=
      hsub _ _
    have hα_iso : ∀ z : (schemeStack (U i)).toSchPseudofunctor.obj ⟨b⟩,
        IsIso ((η.hom.as.app ⟨b⟩).toNatTrans.app z) := fun z =>
      ⟨⟨(η.inv.as.app ⟨b⟩).toNatTrans.app z,
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) η.hom_inv_id,
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) η.inv_hom_id⟩⟩
    have hobj_iso : coproductFibreRepObj r₁ ≅ coproductFibreRepObj r₂ :=
      { hom :=
          { fst := eqToHom hfst_eq
            snd := hΦiso.hom.snd
            w := by
              have hc := hΦiso.hom.w
              rw [hΦhom (coproductFibreRepObj r₁), hΦhom (coproductFibreRepObj r₂),
                hΦfst_eq] at hc
              have hnat_η := (η.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom hfst_eq)
              have hc' : ((η.hom.as.app ⟨b⟩).toNatTrans.app (coproductFibreRepObj r₁).fst) ≫
                  ((qᵢ.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    (coproductFibreRepObj r₂).iso.hom) =
                  ((η.hom.as.app ⟨b⟩).toNatTrans.app (coproductFibreRepObj r₁).fst) ≫
                  ((coproductFibreRepObj r₁).iso.hom ≫
                    (t.app ⟨b⟩).toFunctor.map hΦiso.hom.snd) := by
                rw [← Category.assoc, ← hnat_η, Category.assoc]
                exact hc.trans (Category.assoc _ _ _)
              have := hα_iso (coproductFibreRepObj r₁).fst
              exact (cancel_epi ((η.hom.as.app ⟨b⟩).toNatTrans.app _)).mp hc' }
        inv :=
          { fst := eqToHom hfst_eq.symm
            snd := hΦiso.inv.snd
            w := by
              have hc := hΦiso.inv.w
              rw [hΦhom (coproductFibreRepObj r₂), hΦhom (coproductFibreRepObj r₁),
                hΦfst_inv_eq] at hc
              have hnat_η := (η.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom hfst_eq.symm)
              have hc' : ((η.hom.as.app ⟨b⟩).toNatTrans.app (coproductFibreRepObj r₂).fst) ≫
                  ((qᵢ.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫
                    (coproductFibreRepObj r₁).iso.hom) =
                  ((η.hom.as.app ⟨b⟩).toNatTrans.app (coproductFibreRepObj r₂).fst) ≫
                  ((coproductFibreRepObj r₂).iso.hom ≫
                    (t.app ⟨b⟩).toFunctor.map hΦiso.inv.snd) := by
                rw [← Category.assoc, ← hnat_η, Category.assoc]
                exact hc.trans (Category.assoc _ _ _)
              have := hα_iso (coproductFibreRepObj r₂).fst
              exact (cancel_epi ((η.hom.as.app ⟨b⟩).toNatTrans.app _)).mp hc' }
        hom_inv_id := by
          apply CategoricalPullback.Hom.ext
          · exact hsub _ _
          · exact hsub _ _
        inv_hom_id := by
          apply CategoricalPullback.Hom.ext
          · exact hsub _ _
          · exact hsub _ _ }
    have hEq : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
          (coproductFibreRepObj r₁) =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
          (coproductFibreRepObj r₂) :=
      (isoClass_eq_iff _ _ _).2 ⟨hobj_iso⟩
    rwa [hr₁, hr₂] at hEq
  apply MorphismProperty.relative.of_exists
  intro A g
  let x : (coproductFibreIsoPresheaf qσ t).obj (op A) := g.app (op A) (𝟙 A)
  let rσ : coproductFibreRep qσ t (op A) :=
    coproductFibreRepOfObj (coproductFibreObjOfIsoClass qσ t x)
  have hrσ : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
        (fun b => twoFibreProductMapId qσ t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
        (coproductFibreRepObj rσ) = x := by
    obtain ⟨e⟩ := coproductFibreRepObj_ofObj_iso (coproductFibreObjOfIsoClass qσ t x)
    rw [(isoClass_eq_iff _ _ _).2 ⟨e⟩]
    exact isoClass_coproductFibreObjOfIsoClass qσ t x
  let B : Scheme.{u} := pullback (Limits.Sigma.ι U i) rσ.1
  have het : @Etale B A (pullback.snd (Limits.Sigma.ι U i) rσ.1) := by
    haveI : IsOpenImmersion (Limits.Sigma.ι U i) := by infer_instance
    haveI : IsOpenImmersion (pullback.snd (Limits.Sigma.ι U i) rσ.1) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback _ _) inferInstance
    infer_instance
  let sndB : B ⟶ A := pullback.snd (Limits.Sigma.ι U i) rσ.1
  let fstB : B ⟶ U i := pullback.fst (Limits.Sigma.ι U i) rσ.1
  have hB : fstB ≫ Limits.Sigma.ι U i = sndB ≫ rσ.1 := pullback.condition
  let rσB : coproductFibreRep qσ t (op B) := coproductFibreRepMap sndB.op rσ
  have hφB : rσB.1 = fstB ≫ Limits.Sigma.ι U i := by
    have h1 := hRepMap_fst sndB.op rσ
    simp only [Quiver.Hom.unop_op] at h1
    rw [h1, hB]
  have hψB : rσB.2.1 = sndB ≫ rσ.2.1 := by
    have h1 := hRepMap_snd sndB.op rσ
    simpa using h1
  have hpt : ((schemeStackMap (Limits.Sigma.ι U i)).app ⟨op B⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) (op B)).symm fstB) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U)) (op B)).symm rσB.1 := by
    rw [schemeStackMap_app_obj_point, ← hφB]
  let rᵢ : coproductFibreRep qᵢ t (op B) :=
    ⟨fstB, rσB.2.1,
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op B⟩)).app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) (op B)).symm fstB)).symm ≪≫
        eqToIso (congrArg (qσ.app ⟨op B⟩).toFunctor.obj hpt) ≪≫ rσB.2.2⟩
  let fstPTS : yoneda.obj B ⟶ coproductFibreIsoPresheaf qᵢ t :=
    yonedaEquiv.symm (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
      (fun b => twoFibreProductMapId qᵢ t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
      (coproductFibreRepObj rᵢ))
  have hfstPTS_app : ∀ {C : Scheme.{u}} (h : C ⟶ B),
      fstPTS.app (op C) h =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
          (fun b => twoFibreProductMapId qᵢ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreRepMap h.op rᵢ)) := by
    intro C h
    have h1 : fstPTS.app (op C) h =
        (coproductFibreIsoPresheaf qᵢ t).map h.op
          (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
            (fun b => twoFibreProductMapId qᵢ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
            (coproductFibreRepObj rᵢ)) := by
      simp [fstPTS]
    rw [h1]
    exact coproductFibreIsoPresheaf_map_mk h.op rᵢ
  have eB : coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t rᵢ) ≅
      coproductFibreRepObj rσB := by
    have hfsteq : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U)) (op B)).symm
          (fstB ≫ Limits.Sigma.ι U i) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U)) (op B)).symm rσB.1 :=
      congrArg _ hφB.symm
    simp only [coproductFibreSummandRep_def, coproductFibreRepObj_def]
    refine CategoricalPullback.mkIso (eqToIso hfsteq) (Iso.refl _) ?_
    simp only [rᵢ, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.comp_id]
    erw [eqToHom_map (qσ.app ⟨op B⟩).toFunctor hfsteq]
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
    simp only [Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.comp_id]
    erw [← Category.assoc (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op B⟩)).app _).hom)
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op B⟩)).app _).inv)]
    rw [Iso.hom_inv_id, Category.id_comp]
    erw [eqToIso.hom]
    erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    erw [eqToHom_trans_assoc]
  have hE : ∀ {C : Scheme.{u}} (h : C ⟶ B),
      isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t
            (coproductFibreRepMap h.op rᵢ))) =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreRepMap (h ≫ sndB).op rσ)) := by
    intro C h
    obtain ⟨e1⟩ := hΦobj (coproductFibreRepMap h.op rᵢ)
    obtain ⟨e2⟩ := coproductFibreRepObj_map_iso h.op rᵢ
    obtain ⟨e4⟩ := hΦobj rᵢ
    obtain ⟨e6⟩ := coproductFibreRepObj_map_iso h.op rσB
    obtain ⟨e7a⟩ := coproductFibreRepObj_map_iso h.op (coproductFibreRepMap sndB.op rσ)
    obtain ⟨e7b⟩ := coproductFibreRepObj_map_iso sndB.op rσ
    obtain ⟨e7c⟩ := coproductFibreRepObj_map_iso (h ≫ sndB).op rσ
    let e3 := (Cat.Hom.toNatIso (Φ.naturality h.op.toLoc)).app (coproductFibreRepObj rᵢ)
    let e7d := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} qσ t sndB.op h.op
      (sndB.op ≫ h.op) rfl).app (coproductFibreRepObj rσ)
    refine (isoClass_eq_iff _ _ _).2 ⟨e1.symm ≪≫ (Φ.app ⟨op C⟩).toFunctor.mapIso e2 ≪≫
      e3 ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t h.op).mapIso e4 ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t h.op).mapIso eB ≪≫
      e6.symm ≪≫ e7a ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t h.op).mapIso e7b ≪≫ e7d.symm ≪≫
      e7c.symm⟩
  have hgapp : ∀ {C : Scheme.{u}} (f : C ⟶ A),
      g.app (op C) f =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreRepMap f.op rσ)) := by
    intro C f
    have hnat := NatTrans.naturality_apply g f.op (𝟙 A)
    simp only [yoneda_obj_map, Quiver.Hom.unop_op, Category.comp_id] at hnat
    have hx : g.app (op A) (𝟙 A) = x := rfl
    rw [hx, ← hrσ, coproductFibreIsoPresheaf_map_mk] at hnat
    exact hnat
  have hsquare : fstPTS ≫ m = yoneda.map sndB ≫ g := by
    ext b α
    have hα := hfstPTS_app (C := b.unop) α
    simp only [Opposite.op_unop] at hα
    change m.app b (fstPTS.app b α) = g.app b ((yoneda.map sndB).app b α)
    rw [hα, hm (coproductFibreRepMap α.op rᵢ)]
    have hαsnd : (yoneda.map sndB).app b α = α ≫ sndB := rfl
    rw [hαsnd, hgapp (α ≫ sndB)]
    exact hE α
  have hpb : IsPullback fstPTS (yoneda.map sndB) m g := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk fstPTS (yoneda.map sndB) hsquare) fun s => ?_)
    have hlift : ∀ (b : Scheme.{u}ᵒᵖ) (y : s.pt.obj b), ∃ h : (yoneda.obj B).obj b,
        fstPTS.app b h = s.fst.app b y ∧ (yoneda.map sndB).app b h = s.snd.app b y := by
      intro b y
      let rB : coproductFibreRep qᵢ t b :=
        coproductFibreRepOfObj (coproductFibreObjOfIsoClass qᵢ t (s.fst.app b y))
      have hrB : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
            (fun b => twoFibreProductMapId qᵢ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl)
            (coproductFibreRepObj rB) = s.fst.app b y := by
        obtain ⟨e⟩ := coproductFibreRepObj_ofObj_iso
          (coproductFibreObjOfIsoClass qᵢ t (s.fst.app b y))
        rw [(isoClass_eq_iff _ _ _).2 ⟨e⟩]
        exact isoClass_coproductFibreObjOfIsoClass qᵢ t _
      have hcond : m.app b (s.fst.app b y) = g.app b (s.snd.app b y) := by
        have h := congrArg (fun φ => φ.app b y) s.condition
        simpa using h
      have hclass : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
            (fun b => twoFibreProductMapId qσ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
            (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t rB)) =
          isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
            (fun b => twoFibreProductMapId qσ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
            (coproductFibreRepObj (coproductFibreRepMap (s.snd.app b y).op rσ)) := by
        have h1 := hm rB
        rw [hrB] at h1
        have h2 := hgapp (C := b.unop) (s.snd.app b y)
        simp only [Opposite.op_unop] at h2
        rw [← h1, ← h2]
        exact hcond
      obtain ⟨e⟩ := (isoClass_eq_iff _ _ _).1 hclass
      have hfst_eq : rB.1 ≫ Limits.Sigma.ι U i = (s.snd.app b y) ≫ rσ.1 := by
        have h1 := hIso_fst ⟨e⟩
        rw [hRepMap_fst] at h1
        simp only [coproductFibreSummandRep_def, Quiver.Hom.unop_op] at h1
        exact h1
      refine ⟨pullback.lift rB.1 (s.snd.app b y) hfst_eq, ?_, ?_⟩
      · have hα := hfstPTS_app (pullback.lift rB.1 (s.snd.app b y) hfst_eq)
        simp only [Opposite.op_unop] at hα
        rw [hα]
        apply hm_inj
        rw [hm (coproductFibreRepMap (pullback.lift rB.1 (s.snd.app b y) hfst_eq).op rᵢ),
          hE (pullback.lift rB.1 (s.snd.app b y) hfst_eq),
          pullback.lift_snd rB.1 (s.snd.app b y)]
        have h1 := hm rB
        rw [hrB] at h1
        rw [h1]
        exact hclass.symm
      · have h2 : (yoneda.map sndB).app b (pullback.lift rB.1 (s.snd.app b y) hfst_eq) =
            pullback.lift rB.1 (s.snd.app b y) hfst_eq ≫ sndB := rfl
        rw [h2]
        exact pullback.lift_snd (f := Limits.Sigma.ι U i) (g := rσ.1) rB.1 (s.snd.app b y : b.unop ⟶ A) hfst_eq
    have hℓpair : ∀ {b : Scheme.{u}ᵒᵖ} {α₁ α₂ : (yoneda.obj B).obj b},
        fstPTS.app b α₁ = fstPTS.app b α₂ →
        (yoneda.map sndB).app b α₁ = (yoneda.map sndB).app b α₂ → α₁ = α₂ := by
      intro b α₁ α₂ h1 h2
      apply pullback.hom_ext (f := Limits.Sigma.ι U i) (g := rσ.1)
      · have hc1 := hfstPTS_app α₁
        have hc2 := hfstPTS_app α₂
        simp only [Opposite.op_unop] at hc1 hc2
        rw [hc1, hc2] at h1
        obtain ⟨e⟩ := (isoClass_eq_iff _ _ _).1 h1
        have hf := hIso_fst ⟨e⟩
        rw [hRepMap_fst, hRepMap_fst] at hf
        exact hf
      · have e1 : (yoneda.map sndB).app b α₁ = α₁ ≫ sndB := rfl
        have e2 : (yoneda.map sndB).app b α₂ = α₂ ≫ sndB := rfl
        rw [e1, e2] at h2
        exact h2
    choose ℓapp hℓfst hℓsnd using hlift
    refine ⟨⟨fun b => TypeCat.ofHom (ℓapp b), ?_⟩, ?_, ?_, ?_⟩
    · intro b b' u
      ext y
      change ℓapp b' (s.pt.map u y) = (yoneda.obj B).map u (ℓapp b y)
      apply hℓpair
      · rw [hℓfst b' (s.pt.map u y), NatTrans.naturality_apply s.fst u y,
          ← hℓfst b y, ← NatTrans.naturality_apply fstPTS u (ℓapp b y)]
      · rw [hℓsnd b' (s.pt.map u y), NatTrans.naturality_apply s.snd u y,
          ← hℓsnd b y, ← NatTrans.naturality_apply (yoneda.map sndB) u (ℓapp b y)]
    · ext b y; exact hℓfst b y
    · ext b y; exact hℓsnd b y
    · intro m' hm1 hm2
      ext b y
      change m'.app b y = ℓapp b y
      apply hℓpair
      · rw [hℓfst b y]
        exact congrArg (fun φ => φ.app b y) hm1
      · rw [hℓsnd b y]
        exact congrArg (fun φ => φ.app b y) hm2
  refine ⟨B, fstPTS, pullback.snd (Limits.Sigma.ι U i) rσ.1, ?_, het⟩
  exact hpb

end HodgeAtoms.Stack
