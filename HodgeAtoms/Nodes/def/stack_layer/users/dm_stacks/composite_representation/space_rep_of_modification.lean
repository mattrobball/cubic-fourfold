module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

/-! # Transferring a representation along a modification of the base point -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representation of `F ×_G h_T` along `t₁` gives one along `t₂` when a modification with
invertible components relates `t₂` to `t₁`: the representing space and its projection are
unchanged. -/
@[blueprint "space_rep_of_modification"]
theorem spaceRep_of_modification {F G : SchPseudofunctor.{u}} (hG : IsGroupoidValued G)
    {f : F.StrongTrans G} {T : Scheme.{u}}
    {t₁ t₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (m : Pseudofunctor.StrongTrans.Modification t₂ t₁)
    (R : SpaceRep f t₁) :
    ∃ R' : SpaceRep f t₂, ∃ ei : R'.space ≅ R.space, R'.toBase = ei.hom ≫ R.toBase := by
  classical
  -- the component isomorphisms of the modification, in the groupoid fibres of `G`
  let mi (b : Scheme.{u}ᵒᵖ) (s : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      (t₂.app ⟨b⟩).toFunctor.obj s ≅ (t₁.app ⟨b⟩).toFunctor.obj s := by
    have : IsGroupoid (G.obj ⟨b⟩) := hG b.unop
    exact asIso ((m.app ⟨b⟩).toNatTrans.app s)
  have hmi_hom (b : Scheme.{u}ᵒᵖ) (s : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      (mi b s).hom = (m.app ⟨b⟩).toNatTrans.app s := rfl
  -- the transferred fibre functor: postcompose the comparison isomorphism with `mi`
  let E (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, c.iso ≪≫ (mi b c.snd).symm⟩
      map := fun {c d} k =>
        ⟨k.fst, k.snd, by
          have hw := k.w
          have hnat := (m.app ⟨b⟩).toNatTrans.naturality k.snd
          rw [← hmi_hom, ← hmi_hom] at hnat
          have hconv : (t₁.app ⟨b⟩).toFunctor.map k.snd ≫ (mi b d.snd).inv =
              (mi b c.snd).inv ≫ (t₂.app ⟨b⟩).toFunctor.map k.snd := by
            have h2 : (t₁.app ⟨b⟩).toFunctor.map k.snd =
                (mi b c.snd).inv ≫
                  ((t₂.app ⟨b⟩).toFunctor.map k.snd ≫ (mi b d.snd).hom) := by
              rw [hnat, Iso.inv_hom_id_assoc]
            rw [h2, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simp only [Iso.trans_hom, Iso.symm_hom]
          rw [← Category.assoc, hw, Category.assoc, hconv, ← Category.assoc]⟩
      map_id := fun c => by
        apply CategoricalPullback.hom_ext <;> simp
      map_comp := fun k l => by
        apply CategoricalPullback.hom_ext <;> simp }
  have hE_eqv (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
    let E' (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor :=
      { obj := fun c => ⟨c.fst, c.snd, c.iso ≪≫ mi b c.snd⟩
        map := fun {c d} k =>
          ⟨k.fst, k.snd, by
            have hw := k.w
            have hnat := (m.app ⟨b⟩).toNatTrans.naturality k.snd
            rw [← hmi_hom, ← hmi_hom] at hnat
            simp only [Iso.trans_hom]
            rw [← Category.assoc, hw, Category.assoc, hnat, ← Category.assoc]⟩
        map_id := fun c => by
          apply CategoricalPullback.hom_ext <;> simp
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> simp }
    refine Functor.IsEquivalence.mk' (E' b) ?_ ?_
    · exact NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)) (by
        intro c d k
        apply CategoricalPullback.hom_ext
        · simp; rfl
        · simp; rfl)
    · exact NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)) (by
        intro c d k
        apply CategoricalPullback.hom_ext
        · simp; rfl
        · simp; rfl)
  -- the transferred fibre functor commutes with restriction, via the modification's naturality
  have hEsq : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₂ u := fun {b b'} u => by
    have : IsGroupoid (G.obj ⟨b⟩) := hG b.unop
    have : IsGroupoid (G.obj ⟨b'⟩) := hG b'.unop
    have hEobj (b'' : Scheme.{u}ᵒᵖ)
        (y : CategoricalPullback (f.app ⟨b''⟩).toFunctor (t₁.app ⟨b''⟩).toFunctor) :
        (E b'').obj y = ⟨y.fst, y.snd, y.iso ≪≫ (mi b'' y.snd).symm⟩ := rfl
    have hmi_inv (b'' : Scheme.{u}ᵒᵖ)
        (s : (schemeStack T).toSchPseudofunctor.obj ⟨b''⟩)
        (hI : IsGroupoid (G.obj ⟨b''⟩)) :
        (mi b'' s).inv = CategoryTheory.inv ((m.app ⟨b''⟩).toNatTrans.app s) := by
      have := hI
      rfl
    -- the modification's naturality at `c.snd`, as an equality of components
    have hnat (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor) :
        (m.app ⟨b'⟩).toNatTrans.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            c.snd) ≫
          (t₁.naturality u.toLoc).hom.toNatTrans.app c.snd =
        (t₂.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
          ((G.map u.toLoc).toFunctor.map ((m.app ⟨b⟩).toNatTrans.app c.snd)) := by
      have h := congrArg (fun η => η.toNatTrans.app c.snd) (m.naturality u.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
      exact h
    -- the same equation with all four morphisms inverted
    have key (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor) :
        CategoryTheory.inv ((G.map u.toLoc).toFunctor.map ((m.app ⟨b⟩).toNatTrans.app c.snd)) ≫
          (t₂.naturality u.toLoc).inv.toNatTrans.app c.snd =
        (t₁.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
          CategoryTheory.inv ((m.app ⟨b'⟩).toNatTrans.app
            (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd)) := by
      have hQ : CategoryTheory.inv ((t₁.naturality u.toLoc).hom.toNatTrans.app c.snd) =
          (t₁.naturality u.toLoc).inv.toNatTrans.app c.snd :=
        CategoryTheory.IsIso.inv_eq_of_hom_inv_id
          (Cat.Hom.hom_inv_id_toNatTrans_app (t₁.naturality u.toLoc) c.snd)
      have hR : CategoryTheory.inv ((t₂.naturality u.toLoc).hom.toNatTrans.app c.snd) =
          (t₂.naturality u.toLoc).inv.toNatTrans.app c.snd :=
        CategoryTheory.IsIso.inv_eq_of_hom_inv_id
          (Cat.Hom.hom_inv_id_toNatTrans_app (t₂.naturality u.toLoc) c.snd)
      rw [← hQ, ← hR, ← IsIso.inv_comp, ← IsIso.inv_comp]
      have h2 : (t₂.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
          (G.map u.toLoc).toFunctor.map ((m.app ⟨b⟩).toNatTrans.app c.snd) =
        (m.app ⟨b'⟩).toNatTrans.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          c.snd) ≫ (t₁.naturality u.toLoc).hom.toNatTrans.app c.snd := (hnat c).symm
      simp only [h2]
    refine NatIso.ofComponents (fun c => ?_) ?_
    · -- each component: the two structure isomorphisms agree
      refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      simp only [Functor.comp_obj]
      show (f.app ⟨b'⟩).toFunctor.map
          (Iso.refl (CategoricalPullback.mk ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).fst
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).iso ≪≫
              (mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).symm)).fst).hom ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₂ u).obj
          (CategoricalPullback.mk c.fst c.snd (c.iso ≪≫ (mi b c.snd).symm))).iso.hom =
      (CategoricalPullback.mk ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).fst
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).iso ≪≫
              (mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).symm)).iso.hom ≫
        (t₂.app ⟨b'⟩).toFunctor.map
          (Iso.refl (CategoricalPullback.mk ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).fst
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).iso ≪≫
              (mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).symm)).snd).hom
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
        TauCeti.Stack.twoFiberProduct.map_obj_iso]
      show (f.app { as := b' }).toFunctor.map
          (Iso.refl ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).fst).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso f t₂ u
          { fst := c.fst, snd := c.snd, iso := c.iso ≪≫ (mi b c.snd).symm }).hom =
      (TauCeti.Stack.twoFiberProduct.mapIso f t₁ u c ≪≫
          (mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).symm).hom ≫
        (t₂.app { as := b' }).toFunctor.map
          (Iso.refl ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).hom
      show (f.app { as := b' }).toFunctor.map
          (Iso.refl ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).fst).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso f t₂ u
          { fst := c.fst, snd := c.snd, iso := c.iso ≪≫ (mi b c.snd).symm }).hom =
      ((TauCeti.Stack.twoFiberProduct.mapIso f t₁ u c).hom ≫
          ((mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).symm).hom) ≫
        (t₂.app { as := b' }).toFunctor.map
          (Iso.refl ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).hom
      show (f.app { as := b' }).toFunctor.map (𝟙 _) ≫
          (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (G.map u.toLoc).toFunctor.map (c.iso.hom ≫ (mi b c.snd).inv) ≫
              (t₂.naturality u.toLoc).inv.toNatTrans.app c.snd =
        (((f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (G.map u.toLoc).toFunctor.map c.iso.hom ≫
                (t₁.naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            (mi b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd).inv) ≫
          (t₂.app { as := b' }).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      simp only [Category.id_comp, Category.comp_id]
      rw [CategoryTheory.Functor.map_comp]
      erw [Category.assoc]
      erw [Category.assoc]
      erw [Category.assoc]
      rw [hmi_inv b c.snd (hG b.unop),
        hmi_inv b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t₁ u).obj c).snd
          (hG b'.unop),
        CategoryTheory.Functor.map_inv]
      exact congrArg (fun h => (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (G.map u.toLoc).toFunctor.map c.iso.hom ≫ h) (key c)
    · intro c d k
      apply CategoricalPullback.hom_ext
      · exact Category.comp_id _ |>.trans (Category.id_comp _).symm
      · exact Category.comp_id _ |>.trans (Category.id_comp _).symm

  let R' : SpaceRep f t₂ :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ E b
      isEquivalence := fun b => by
        have := R.isEquivalence b
        have := hE_eqv b
        exact inferInstance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hEsq u) ≪≫
          (Functor.associator _ _ _).symm }
  exact ⟨R', Iso.refl R'.space, rfl⟩

end HodgeAtoms.Stack
