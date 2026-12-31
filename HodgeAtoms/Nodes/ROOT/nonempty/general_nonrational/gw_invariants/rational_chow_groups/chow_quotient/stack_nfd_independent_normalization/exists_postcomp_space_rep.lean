module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Postcomposing a morphism `p : A ⟶ B₁` of stacks in groupoids with an equivalence `eB : B₁ ≃ B₂`
transfers an algebraic-space representation of `A ×_{B₁} h_T` (for `t ∘ eB' : h_T ⟶ B₁`) to one of
`A ×_{B₂} h_T` with the same base projection `toBase`. -/
@[blueprint "stack_nfd_independent_normalization.exists_postcomp_space_rep"]
theorem exists_postcompSpaceRep {A B₁ B₂ : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom A B₁)
    (eB : StackInGroupoids.Hom B₁ B₂) (eB' : StackInGroupoids.Hom B₂ B₁)
    (ηBB' : Pseudofunctor.StrongTrans.Modification
      (eB.vcomp eB') (Pseudofunctor.StrongTrans.id _))
    (ηB'B : Pseudofunctor.StrongTrans.Modification
      (eB'.vcomp eB) (Pseudofunctor.StrongTrans.id _))
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) B₂)
    (R₁ : SpaceRep p (t.vcomp eB')) :
    ∃ R₂ : SpaceRep (p.vcomp eB) t, R₂.space = R₁.space ∧ HEq R₂.toBase R₁.toBase := by
  let grpdIso {C : StackInGroupoids.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : C.toSchPseudofunctor.obj ⟨b⟩} (f : x ⟶ y) : x ≅ y :=
    letI : IsGroupoid (C.toSchPseudofunctor.obj ⟨b⟩) := C.isGroupoid b.unop
    @asIso _ _ _ _ f (IsGroupoid.all_isIso f)
  let isoBB' (b : Scheme.{u}ᵒᵖ) (x : B₁.toSchPseudofunctor.obj ⟨b⟩) :
      (eB'.app ⟨b⟩).toFunctor.obj ((eB.app ⟨b⟩).toFunctor.obj x) ≅ x :=
    grpdIso (C := B₁) ((ηBB'.app ⟨b⟩).toNatTrans.app x)
  let isoB'B (b : Scheme.{u}ᵒᵖ) (y : B₂.toSchPseudofunctor.obj ⟨b⟩) :
      (eB.app ⟨b⟩).toFunctor.obj ((eB'.app ⟨b⟩).toFunctor.obj y) ≅ y :=
    grpdIso (C := B₂) ((ηB'B.app ⟨b⟩).toNatTrans.app y)
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (p.app ⟨b⟩).toFunctor ((t.vcomp eB').app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((p.vcomp eB).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd,
        (eB.app ⟨b⟩).toFunctor.mapIso c.iso ≪≫ isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)⟩
      map := fun {c d} m => ⟨m.fst, m.snd, by
        dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
        have h1 := congrArg ((eB.app ⟨b⟩).toFunctor.map) m.w
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h1
        have h2 := (ηB'B.app ⟨b⟩).toNatTrans.naturality ((t.app ⟨b⟩).toFunctor.map m.snd)
        erw [← Category.assoc, h1, Category.assoc, h2]
        erw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
        rfl⟩
      map_id := fun c => by apply CategoricalPullback.hom_ext <;> simp
      map_comp := fun m n => by apply CategoricalPullback.hom_ext <;> simp }
  have hF_eqv : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := by
    intro b
    have heB_eqv : (eB.app ⟨b⟩).toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' (eB'.app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun x => (isoBB' b x).symm) (fun {x y} k => by
          have hnat := (ηBB'.app ⟨b⟩).toNatTrans.naturality k
          dsimp only [Iso.symm_hom]
          rw [← cancel_mono (isoBB' b y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc]
          erw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rfl))
        (NatIso.ofComponents (fun y => isoB'B b y) (fun {x y} k =>
          (ηB'B.app ⟨b⟩).toNatTrans.naturality k))
    refine
      { faithful := ⟨fun {c d} m₁ m₂ hm => by
          apply CategoricalPullback.hom_ext
          · change ((F b).map m₁).fst = ((F b).map m₂).fst
            exact congrArg CategoricalPullback.Hom.fst hm
          · change ((F b).map m₁).snd = ((F b).map m₂).snd
            exact congrArg CategoricalPullback.Hom.snd hm⟩
        full := ⟨fun {c d} m => by
          have hw : (p.app ⟨b⟩).toFunctor.map m.fst ≫ d.iso.hom =
              c.iso.hom ≫ ((t.vcomp eB').app ⟨b⟩).toFunctor.map m.snd := by
            apply (eB.app ⟨b⟩).toFunctor.map_injective
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            apply (cancel_mono (isoB'B b ((t.app ⟨b⟩).toFunctor.obj d.snd)).hom).1
            have h2 := (ηB'B.app ⟨b⟩).toNatTrans.naturality ((t.app ⟨b⟩).toFunctor.map m.snd)
            have hm_w := m.w
            dsimp only [F] at hm_w
            erw [Iso.trans_hom, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
              CategoryTheory.Functor.mapIso_hom] at hm_w
            erw [Category.assoc, Category.assoc, h2, ← Category.assoc]
            erw [Category.assoc] at hm_w
            erw [Category.assoc]
            exact hm_w
          exact ⟨⟨m.fst, m.snd, hw⟩, rfl⟩⟩
        essSurj := ⟨fun d => by
          let e_c : (p.app ⟨b⟩).toFunctor.obj d.fst ≅ ((t.vcomp eB').app ⟨b⟩).toFunctor.obj d.snd :=
            (eB.app ⟨b⟩).toFunctor.preimageIso
              (d.iso ≪≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj d.snd)).symm)
          let c' : CategoricalPullback (p.app ⟨b⟩).toFunctor ((t.vcomp eB').app ⟨b⟩).toFunctor :=
            ⟨d.fst, d.snd, e_c⟩
          refine ⟨c', ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
          dsimp only [F, c', Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          change d.iso.hom = (eB.app ⟨b⟩).toFunctor.map e_c.hom ≫ (isoB'B b _).hom
          have hpre : (eB.app ⟨b⟩).toFunctor.map e_c.hom =
              d.iso.hom ≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj d.snd)).inv :=
            (eB.app ⟨b⟩).toFunctor.map_preimage _
          erw [hpre, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩ }
  let E (b : Scheme.{u}ᵒᵖ) := R₁.equiv b ⋙ F b
  have hE_eqv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := fun b =>
    haveI := R₁.isEquivalence b
    haveI := hF_eqv b
    inferInstance
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).map u.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p.vcomp eB) t u := by
    intro b b' u
    have h2fp : ∀ {X₁ Y₁ Z₁ : SchPseudofunctor.{u}} (f : X₁.StrongTrans Y₁) (g : Z₁.StrongTrans Y₁)
        (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Y₁.map u.toLoc).toFunctor.map c.iso.hom ≫
            (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
      intro X₁ Y₁ Z₁ f g c; rfl
    have hNatF : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p (t.vcomp eB') u ⋙ F b' ≅
        F b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p.vcomp eB) t u := by
      refine NatIso.ofComponents (fun c => ?_) (fun {c d} m => ?_)
      · refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
        dsimp only [F, Functor.comp_obj, Iso.refl_hom]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p.vcomp eB) t u).obj ((F b).obj c)).iso.hom =
          (eB.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p (t.vcomp eB') u).obj c).iso.hom ≫
            (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom
        have hL := h2fp (p.vcomp eB) t ((F b).obj c)
        have hR := h2fp p (t.vcomp eB') c
        rw [hL, hR]
        change ((p.vcomp eB).naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((eB.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
          (eB.app ⟨b'⟩).toFunctor.map
            ((p.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (B₁.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
              ((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom
        have hmod := congrArg (fun α => α.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd))
          (ηB'B.naturality u.toLoc)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
        have h1 : (eB.app ⟨b'⟩).toFunctor.map ((p.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (eB.app ⟨b'⟩).toFunctor.map ((B₁.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom =
            ((p.vcomp eB).naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((eB.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd := by
          have hcp1 : ((p.vcomp eB).naturality u.toLoc).hom.toNatTrans.app c.fst =
              (eB.app ⟨b'⟩).toFunctor.map ((p.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj c.fst) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app p eB u.toLoc c.fst
          have hmapB₂ : (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((eB.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd :=
            CategoryTheory.Functor.map_comp_assoc _ _ _ _
          have hstep : ((p.vcomp eB).naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((eB.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
              (eB.app ⟨b'⟩).toFunctor.map ((p.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj c.fst) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd :=
            (congrArg (_ ≫ ·) hmapB₂).trans ((congrArg (· ≫ _) hcp1).trans (Category.assoc _ _ _))
          refine Eq.trans ?_ hstep.symm
          apply congrArg (_ ≫ ·)
          have hnat_eB : (eB.app ⟨b'⟩).toFunctor.map ((B₁.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app (((t.vcomp eB').app ⟨b⟩).toFunctor.obj c.snd) =
              (eB.naturality u.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj c.fst) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB.app ⟨b⟩).toFunctor.map c.iso.hom) :=
            (Cat.Hom.toNatIso (eB.naturality u.toLoc)).hom.naturality c.iso.hom
          refine Eq.trans ?_ ((reassoc_of% hnat_eB) _)
          apply congrArg (_ ≫ ·)
          apply (cancel_epi ((eB.app ⟨b'⟩).toFunctor.map
            (((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd))).1
          have hinv : ((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              ((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd = 𝟙 _ :=
            (Cat.Hom.toNatIso ((t.vcomp eB').naturality u.toLoc)).hom_inv_id_app c.snd
          have hLcancel : (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
              (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
              (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom =
              (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom :=
            (CategoryTheory.Functor.map_comp_assoc _ _ _ _).symm.trans
              ((congrArg (fun k => (eB.app ⟨b'⟩).toFunctor.map k ≫ _) hinv).trans
                ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)))
          refine Eq.trans hLcancel ?_
          apply (cancel_mono ((t.naturality u.toLoc).hom.toNatTrans.app c.snd)).1
          have hinv_t : (t.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
              (t.naturality u.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
            (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv_hom_id_app c.snd
          have hRcancel : ((eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app (((t.vcomp eB').app ⟨b⟩).toFunctor.obj c.snd) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
              (t.naturality u.toLoc).hom.toNatTrans.app c.snd =
              (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app (((t.vcomp eB').app ⟨b⟩).toFunctor.obj c.snd) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom := by
            repeat rw [Category.assoc]
            rw [hinv_t]
            exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
          refine Eq.trans ?_ hRcancel.symm
          have hcp2 : ((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd =
              (eB'.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
              (eB'.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app t eB' u.toLoc c.snd
          have hmod' : (eB.app ⟨b'⟩).toFunctor.map
              ((eB'.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd)) ≫
            (eB.naturality u.toLoc).hom.toNatTrans.app
              ((eB'.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd)) ≫
            (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) =
            (isoB'B b' ((B₂.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((t.app ⟨b⟩).toFunctor.obj c.snd))).hom := by
            have hcp3 : ((eB'.vcomp eB).naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) =
                (eB.app ⟨b'⟩).toFunctor.map ((eB'.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd)) ≫
                (eB.naturality u.toLoc).hom.toNatTrans.app ((eB'.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd)) :=
              Pseudofunctor.StrongTrans.comp_naturality_hom_app eB' eB u.toLoc ((t.app ⟨b⟩).toFunctor.obj c.snd)
            have hid : ((Pseudofunctor.StrongTrans.id B₂.toSchPseudofunctor).naturality u.toLoc).hom.toNatTrans.app
                ((t.app ⟨b⟩).toFunctor.obj c.snd) = 𝟙 _ := by
              simp [Pseudofunctor.StrongTrans.id]
            have hmod0 : ((eB'.vcomp eB).naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
                (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom) =
                (isoB'B b' ((B₂.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((t.app ⟨b⟩).toFunctor.obj c.snd))).hom ≫ 𝟙 _ :=
              hmod.symm.trans (congrArg (_ ≫ ·) hid)
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hcp3).symm.trans (hmod0.trans (Category.comp_id _)))
          have hnat_η : (eB.app ⟨b'⟩).toFunctor.map
              ((eB'.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app c.snd)) ≫
              (isoB'B b' ((B₂.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd))).hom =
              (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom ≫
              (t.naturality u.toLoc).hom.toNatTrans.app c.snd :=
            (ηB'B.app ⟨b'⟩).toNatTrans.naturality ((t.naturality u.toLoc).hom.toNatTrans.app c.snd)
          have hRexp : (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
              (eB.naturality u.toLoc).hom.toNatTrans.app (((t.vcomp eB').app ⟨b⟩).toFunctor.obj c.snd) ≫
              (B₂.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoB'B b ((t.app ⟨b⟩).toFunctor.obj c.snd)).hom =
              (eB.app ⟨b'⟩).toFunctor.map
                ((eB'.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app c.snd)) ≫
              (isoB'B b' ((B₂.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                ((t.app ⟨b⟩).toFunctor.obj c.snd))).hom :=
            (congrArg (· ≫ _) (congrArg (eB.app ⟨b'⟩).toFunctor.map hcp2)).trans
              ((CategoryTheory.Functor.map_comp_assoc _ _ _ _).trans (congrArg (_ ≫ ·) hmod'))
          exact hnat_η.symm.trans hRexp.symm
        have hRmap : (eB.app ⟨b'⟩).toFunctor.map
            ((p.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (B₁.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
              ((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom =
            (eB.app ⟨b'⟩).toFunctor.map ((p.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (eB.app ⟨b'⟩).toFunctor.map ((B₁.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (eB.app ⟨b'⟩).toFunctor.map (((t.vcomp eB').naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            (isoB'B b' ((t.app ⟨b'⟩).toFunctor.obj ((schemeStack T |>.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))).hom :=
          (CategoryTheory.Functor.map_comp_assoc _ _ _ _).trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp_assoc _ _ _ _))
        exact h1.symm.trans hRmap.symm
      · apply CategoricalPullback.hom_ext
        · change (A.toSchPseudofunctor.map u.toLoc).toFunctor.map m.fst ≫ 𝟙 _ =
            𝟙 _ ≫ (A.toSchPseudofunctor.map u.toLoc).toFunctor.map m.fst
          rw [Category.comp_id, Category.id_comp]
        · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map m.snd ≫ 𝟙 _ =
            𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map m.snd
          rw [Category.comp_id, Category.id_comp]
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (R₁.naturality u) (F b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (R₁.equiv b) hNatF ≪≫
      (Functor.associator _ _ _).symm
  refine ⟨{
    space := R₁.space
    isAlgebraicSpace := R₁.isAlgebraicSpace
    equiv := E
    isEquivalence := hE_eqv
    naturality := hNat }, rfl, heq_of_eq ?_⟩
  ext b x
  rfl

end HodgeAtoms.Stack
