module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The identity of a stack in groupoids is representable by algebraic spaces. -/
@[blueprint "stack_identity_representable"]
theorem stackIdentity_isRepresentable (X : StackInGroupoids.{u}) :
    IsRepresentableWith (fun _ _ _ => True) (𝟙 X.toSchPseudofunctor) := by
  refine ⟨X.isGroupoid, X.isGroupoid, fun T t => ?_⟩
  refine ⟨?_, trivial⟩
  let idX : X.toSchPseudofunctor.StrongTrans X.toSchPseudofunctor := 𝟙 X.toSchPseudofunctor
  let eqv (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (idX.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun y =>
        { fst := (t.app ⟨b⟩).toFunctor.obj y
          snd := y
          iso := Iso.refl _ }
      map := fun {y₁ y₂} k =>
        { fst := (t.app ⟨b⟩).toFunctor.map k
          snd := k
          w := by
            erw [Category.comp_id, Category.id_comp]
            rfl }
      map_id := fun y => by
        apply Limits.CategoricalPullback.hom_ext
        · exact CategoryTheory.Functor.map_id _ _
        · rfl
      map_comp := fun k₁ k₂ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact CategoryTheory.Functor.map_comp _ _ _
        · rfl }
  refine
    { space := yoneda.obj T
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T
      equiv := eqv
      isEquivalence := fun b =>
        ({ functor := eqv b
           inverse := Limits.CategoricalPullback.π₂ _ _
           unitIso := NatIso.ofComponents (fun y => Iso.refl y) (by
             intros
             erw [Category.comp_id, Category.id_comp]
             rfl)
           counitIso := NatIso.ofComponents
             (fun p => Limits.CategoricalPullback.mkIso p.iso.symm (Iso.refl p.snd)
               (by
                 change p.iso.inv ≫ p.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 p.snd)
                 rw [p.iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]))
             (by
               intro p q m
               apply Limits.CategoricalPullback.hom_ext
               · let ep : p.fst ≅ (t.app ⟨b⟩).toFunctor.obj p.snd := p.iso
                 let eq : q.fst ≅ (t.app ⟨b⟩).toFunctor.obj q.snd := q.iso
                 change (t.app ⟨b⟩).toFunctor.map m.snd ≫ eq.inv = ep.inv ≫ m.fst
                 have hw : m.fst ≫ eq.hom = ep.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := m.w
                 rw [Iso.comp_inv_eq, Category.assoc, hw, Iso.inv_hom_id_assoc]
               · change m.snd ≫ 𝟙 q.snd = 𝟙 p.snd ≫ m.snd
                 rw [Category.comp_id, Category.id_comp])
           functor_unitIso_comp := fun y => by
             apply Limits.CategoricalPullback.hom_ext
             · let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := y
               change (t.app ⟨b⟩).toFunctor.map (𝟙 y') ≫ 𝟙 _ = 𝟙 _
               rw [CategoryTheory.Functor.map_id, Category.comp_id]
             · change 𝟙 y ≫ 𝟙 y = 𝟙 y
               rw [Category.comp_id] } :
          Equivalence ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩)
            (Limits.CategoricalPullback (idX.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)).isEquivalence_functor
      naturality := fun {b b'} u =>
        NatIso.ofComponents
          (fun y =>
            Limits.CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app y)
              (Iso.refl _)
              (by
                simp only [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan, eqv, idX]
                simp [CatCommSq.iso, Cat.Hom.toNatIso]
                let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := y
                change (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app y' ≫
                    𝟙 _ ≫
                      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        (𝟙 ((t.app ⟨b⟩).toFunctor.obj y')) ≫
                        (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.app y' =
                    𝟙 _ ≫
                      (t.app ⟨b'⟩).toFunctor.map
                        (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj y'))
                rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                  Category.id_comp, Category.id_comp]
                erw [Category.id_comp]
                exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom_inv_id_app y'))
          (by
            intro y₁ y₂ k
            apply Limits.CategoricalPullback.hom_ext
            · exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k
            · change ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k ≫ 𝟙 _ =
                𝟙 _ ≫ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k
              rw [Category.comp_id, Category.id_comp]) }

end HodgeAtoms.Stack
