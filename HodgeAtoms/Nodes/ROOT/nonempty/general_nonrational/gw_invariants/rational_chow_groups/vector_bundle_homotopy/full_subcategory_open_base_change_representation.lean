module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A full subcategory whose objects over `S` are exactly the maps `S → V` has the expected
space representation after pullback to a test scheme. -/
@[blueprint "full_subcategory_open_base_change_representation"]
theorem fullSubcategoryOpenBaseChangeRepresentation
    {X : StackInGroupoids.{u}}
    (P : X.toSchPseudofunctor.ObjectProperty)
    [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (V : T.Opens)
    (hV : ∀ (S : Scheme.{u}) (s : S ⟶ T),
      P.prop ⟨op S⟩ ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ↔
        ∃ v : S ⟶ V.toScheme, v ≫ V.ι = s) :
    ∃ (R : SpaceRep P.ι t) (e : R.space ≅ yoneda.obj V.toScheme),
      IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := by
  classical
  have hAlg : IsAlgebraicSpace (yoneda.obj V.toScheme) := by
    simpa only [AlgSpace.ofScheme_obj_obj] using (AlgSpace.ofScheme.obj V.toScheme).property
  have hMono : Mono V.ι := inferInstance
  have hSub : ∀ {α : Type u} {x y : ULift.{u + 1} (Discrete α)} (f g : x ⟶ y), f = g :=
    fun {_ x y} f g => Subsingleton.elim (α := x.down ⟶ y.down) f g
  have hHomExt : ∀ {b : Scheme.{u}ᵒᵖ} {a c : P.fullsubcategory.obj ⟨b⟩} {f g : a ⟶ c},
      f.hom = g.hom → f = g := by
    intro b a c f g h; cases f; cases g; cases h; rfl
  let equivF : ∀ b : Scheme.{u}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.toScheme)).obj ⟨b⟩ ⥤
        CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun v =>
        { fst := ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨v.down.as ≫ V.ι⟩⟩,
            (hV b.unop (v.down.as ≫ V.ι)).mpr ⟨v.down.as, rfl⟩⟩
          snd := ⟨⟨v.down.as ≫ V.ι⟩⟩
          iso := Iso.refl _ }
      map := fun {v₁ v₂} φ =>
        eqToHom (congrArg (fun v : ULift.{u + 1} (Discrete (b.unop ⟶ V.toScheme)) =>
          ({ fst := ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨v.down.as ≫ V.ι⟩⟩,
              (hV b.unop (v.down.as ≫ V.ι)).mpr ⟨v.down.as, rfl⟩⟩
             snd := ⟨⟨v.down.as ≫ V.ι⟩⟩
             iso := Iso.refl _ } :
            CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
          (ULift.ext (Discrete.ext (Discrete.eq_of_hom φ))))
      map_id := fun _ => rfl
      map_comp := fun _ _ => by simp }
  have hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
    intro b
    have hLift : ∀ c : CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
        ∃ v : b.unop ⟶ V.toScheme, v ≫ V.ι = c.snd.down.as := by
      intro c
      have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
        Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
          (P := P) ⟨b⟩
      have hc : P.prop ⟨b⟩ ((t.app ⟨b⟩).toFunctor.obj c.snd) :=
        (P.prop ⟨b⟩).prop_of_iso c.iso c.fst.property
      exact (hV b.unop c.snd.down.as).mp (by
        rcases h : c.snd with ⟨⟨s⟩⟩
        rw [h] at hc
        exact hc)
    let invF : CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.toScheme)).obj ⟨b⟩ :=
      { obj := fun c => ⟨⟨Classical.choose (hLift c)⟩⟩
        map := fun {c₁ c₂} φ => by
          have hs : c₁.snd.down.as = c₂.snd.down.as := Discrete.eq_of_hom φ.snd
          have hv : Classical.choose (hLift c₁) = Classical.choose (hLift c₂) :=
            (cancel_mono V.ι).mp <|
              (Classical.choose_spec (hLift c₁)).trans (hs.trans (Classical.choose_spec (hLift c₂)).symm)
          exact eqToHom (congrArg (fun v : b.unop ⟶ V.toScheme =>
            (⟨⟨v⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V.toScheme)))) hv)
        map_id := fun _ => rfl
        map_comp := fun _ _ => hSub _ _ }
    let unitIso : 𝟭 _ ≅ equivF b ⋙ invF :=
      NatIso.ofComponents (fun v => eqToIso (by
        apply ULift.ext; apply Discrete.ext
        exact ((cancel_mono V.ι).mp (Classical.choose_spec (hLift ((equivF b).obj v)))).symm))
        (fun {v₁ v₂} _ => hSub _ _)
    let counitIso : invF ⋙ equivF b ≅ 𝟭 _ :=
      NatIso.ofComponents (fun c =>
        let hsnd : ((equivF b).obj (invF.obj c)).snd = c.snd :=
          ULift.ext (Discrete.ext (Classical.choose_spec (hLift c)))
        { hom :=
            { fst := ObjectProperty.homMk
                ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ c.iso.inv)
              snd := eqToHom hsnd
              w := by
                change ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ c.iso.inv) ≫ c.iso.hom =
                  𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
                simp }
          inv :=
            { fst := ObjectProperty.homMk
                (c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm))
              snd := eqToHom hsnd.symm
              w := by
                change (c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)) ≫ 𝟙 _ =
                  c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)
                simp }
          hom_inv_id := by
            apply CategoricalPullback.hom_ext
            · apply hHomExt
              change ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ c.iso.inv) ≫
                  (c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)) = 𝟙 _
              rw [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
                eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
            · exact hSub _ _
          inv_hom_id := by
            apply CategoricalPullback.hom_ext
            · apply hHomExt
              change (c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)) ≫
                  ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ c.iso.inv) = 𝟙 _
              rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans,
                eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
            · exact hSub _ _ })
        (fun {c₁ c₂} φ => by
          apply CategoricalPullback.hom_ext
          · apply hHomExt
            have hsnd₁ : ((equivF b).obj (invF.obj c₁)).snd = c₁.snd :=
              ULift.ext (Discrete.ext (Classical.choose_spec (hLift c₁)))
            have hsnd₂ : ((equivF b).obj (invF.obj c₂)).snd = c₂.snd :=
              ULift.ext (Discrete.ext (Classical.choose_spec (hLift c₂)))
            have hv : Classical.choose (hLift c₁) = Classical.choose (hLift c₂) :=
              (cancel_mono V.ι).mp <|
                (Classical.choose_spec (hLift c₁)).trans
                  ((Discrete.eq_of_hom φ.snd).trans (Classical.choose_spec (hLift c₂)).symm)
            have hEqSnd : ((equivF b).obj (invF.obj c₁)).snd =
                ((equivF b).obj (invF.obj c₂)).snd :=
              ULift.ext (Discrete.ext (congrArg (· ≫ V.ι) hv))
            have hφfst : (P.ι.app ⟨b⟩).toFunctor.map φ.fst ≫ c₂.iso.hom =
                c₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map φ.snd := φ.w
            have hφinv : c₁.iso.inv ≫ (P.ι.app ⟨b⟩).toFunctor.map φ.fst =
                (t.app ⟨b⟩).toFunctor.map φ.snd ≫ c₂.iso.inv := by
              rw [Iso.inv_comp_eq, ← Category.assoc, ← hφfst, Category.assoc, Iso.hom_inv_id,
                Category.comp_id]
            have hmapEq0 : ∀ {v₁ v₂ :
                  (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.toScheme)).obj ⟨b⟩}
                (ψ : v₁ ⟶ v₂) (h : ((equivF b).obj v₁).snd = ((equivF b).obj v₂).snd),
                ((equivF b).map ψ).fst.hom = (t.app ⟨b⟩).toFunctor.map (eqToHom h) := by
              intro v₁ v₂ ψ h
              have hv' : v₁ = v₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom ψ))
              subst hv'
              have hψ : ψ = 𝟙 v₁ := hSub _ _
              subst hψ
              rw [(equivF b).map_id]
              simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
              rfl
            have hmapEq : ((equivF b).map (invF.map φ)).fst.hom =
                (t.app ⟨b⟩).toFunctor.map (eqToHom hEqSnd) :=
              hmapEq0 (invF.map φ) hEqSnd
            change ((equivF b).map (invF.map φ)).fst.hom ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd₂) ≫ c₂.iso.inv) =
              ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd₁) ≫ c₁.iso.inv) ≫
                (P.ι.app ⟨b⟩).toFunctor.map φ.fst
            rw [hmapEq, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              Category.assoc, hφinv, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
            congr 2
            exact hSub _ _
          · exact hSub _ _)
    exact Functor.IsEquivalence.mk' invF unitIso counitIso
  let R : SpaceRep P.ι t :=
    { space := yoneda.obj V.toScheme
      isAlgebraicSpace := hAlg
      equiv := equivF
      isEquivalence := hEquiv
      naturality := fun {b b'} u =>
        NatIso.ofComponents (fun v =>
          let hassoc : ((((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.toScheme)).map u.toLoc).toFunctor ⋙
                equivF b').obj v).snd =
              ((equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj v).snd :=
            ULift.ext (Discrete.ext (Category.assoc u.unop v.down.as V.ι))
          let eT :=
            (t.app ⟨b'⟩).toFunctor.mapIso (eqToIso hassoc) ≪≫
            ((equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj v).iso.symm
          { hom :=
              { fst := ObjectProperty.homMk eT.hom
                snd := eqToHom hassoc
                w := by
                  change eT.hom ≫ ((equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj v).iso.hom =
                    𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hassoc)
                  simp only [eT, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
                    eqToIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
            inv :=
              { fst := ObjectProperty.homMk eT.inv
                snd := eqToHom hassoc.symm
                w := by
                  change eT.inv ≫ 𝟙 _ =
                    ((equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj v).iso.hom ≫
                      (t.app ⟨b'⟩).toFunctor.map (eqToHom hassoc.symm)
                  simp only [eT, Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
                    eqToIso.inv, Category.comp_id] }
            hom_inv_id := by
              apply CategoricalPullback.hom_ext
              · apply hHomExt; exact eT.hom_inv_id
              · exact hSub _ _
            inv_hom_id := by
              apply CategoricalPullback.hom_ext
              · apply hHomExt; exact eT.inv_hom_id
              · exact hSub _ _ })
          (fun {v₁ v₂} φ => by
            have hv : v₁ = v₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom φ))
            subst hv
            have hφ : φ = 𝟙 v₁ := hSub _ _
            subst hφ
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]) }
  refine ⟨R, Iso.refl _, ?_⟩
  have hbase : R.toBase = yoneda.map V.ι := by
    ext b v
    rfl
  have hpre : yoneda.preimage ((Iso.refl R.space).inv ≫ R.toBase) = V.ι := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, Iso.refl_inv, Category.id_comp, hbase]
  rw [hpre]
  infer_instance

end HodgeAtoms.Stack
