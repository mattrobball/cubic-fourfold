module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Pseudofunctor AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The constant-true object property on a stack in groupoids `Z` defines a closed substack of
`Z` (the whole stack `Z` as a closed substack of itself). -/
@[blueprint "stack_top_is_closed_substack"]
theorem top_isClosedSubstack (Z : StackInGroupoids.{u}) :
    ∃ W : ClosedSubstack Z, W.objects.prop = fun _ _ => ⊤ := by
  let P : Z.toSchPseudofunctor.ObjectProperty := ⟨fun _ _ => ⊤⟩
  have hIso : P.IsClosedUnderIsomorphisms := ⟨fun _ => ⟨fun _ _ => trivial⟩⟩
  have hRes : P.IsClosedUnderMapObj := ⟨fun _ _ => trivial⟩
  have := hIso
  have := hRes
  have hStack : P.fullsubcategory.IsStack Scheme.fppfTopology := by
    have : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
    have hGrp : ∀ S : Scheme.{u}ᵒᵖ, IsGroupoid (Z.toSchPseudofunctor.obj ⟨S⟩) := fun S =>
      Z.isGroupoid S.unop
    rw [SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology hGrp P]
    intro T x R _hR _hlocal
    exact trivial
  refine ⟨ClosedSubstack.mk P hIso hRes hStack ?_, rfl⟩
  unfold IsClosedImmersion IsRepresentableWith
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact objectProperty_fullsubcategory_isGroupoid Z P T
  · intro T
    exact Z.isGroupoid T
  · intro T t
    let eqv (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun y =>
          { fst := ⟨(t.app ⟨b⟩).toFunctor.obj y, trivial⟩
            snd := y
            iso := Iso.refl _ }
        map := fun {y₁ y₂} k =>
          { fst := ObjectProperty.homMk ((t.app ⟨b⟩).toFunctor.map k)
            snd := k
            w := by
              erw [Category.comp_id, Category.id_comp]
              rfl }
        map_id := fun y => by
          apply Limits.CategoricalPullback.hom_ext
          · exact ObjectProperty.hom_ext _ (CategoryTheory.Functor.map_id _ _)
          · rfl
        map_comp := fun k₁ k₂ => by
          apply Limits.CategoricalPullback.hom_ext
          · exact ObjectProperty.hom_ext _ (CategoryTheory.Functor.map_comp _ _ _)
          · rfl }
    let R : SpaceRep P.ι t :=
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
               (fun p => Limits.CategoricalPullback.mkIso
                 (ObjectProperty.isoMk _ p.iso.symm) (Iso.refl p.snd) (by
                   change p.iso.inv ≫ p.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 p.snd)
                   rw [p.iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]))
               (by
                 intro p q m
                 apply Limits.CategoricalPullback.hom_ext
                 · apply ObjectProperty.hom_ext
                   have hw : (P.ι.app ⟨b⟩).toFunctor.map m.fst ≫ q.iso.hom =
                     p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := m.w
                   have hw' : m.fst.hom ≫ q.iso.hom =
                     p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := hw
                   refine (CategoryTheory.Iso.comp_inv_eq q.iso).mpr ?_
                   change (t.app ⟨b⟩).toFunctor.map m.snd =
                     (p.iso.inv ≫ m.fst.hom) ≫ q.iso.hom
                   calc (t.app ⟨b⟩).toFunctor.map m.snd
                       = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map m.snd := (Category.id_comp _).symm
                     _ = (p.iso.inv ≫ p.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map m.snd :=
                         by rw [p.iso.inv_hom_id]
                     _ = p.iso.inv ≫ (p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd) :=
                         Category.assoc _ _ _
                     _ = p.iso.inv ≫ (m.fst.hom ≫ q.iso.hom) :=
                         congrArg (fun x => p.iso.inv ≫ x) hw'.symm
                     _ = (p.iso.inv ≫ m.fst.hom) ≫ q.iso.hom :=
                         (Category.assoc _ _ _).symm
                 · change m.snd ≫ 𝟙 q.snd = 𝟙 p.snd ≫ m.snd
                   rw [Category.comp_id, Category.id_comp])
             functor_unitIso_comp := fun y => by
               apply Limits.CategoricalPullback.hom_ext
               · apply ObjectProperty.hom_ext
                 change (t.app ⟨b⟩).toFunctor.map (𝟙 y) ≫ 𝟙 _ = 𝟙 _
                 calc (t.app ⟨b⟩).toFunctor.map (𝟙 y) ≫ 𝟙 _
                     = 𝟙 _ ≫ 𝟙 _ := congrArg (· ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _)
                   _ = 𝟙 _ := Category.comp_id _
               · change 𝟙 y ≫ 𝟙 y = 𝟙 y
                 rw [Category.comp_id] } :
            Equivalence ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩)
              (Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)).isEquivalence_functor
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun y =>
              Limits.CategoricalPullback.mkIso
                (ObjectProperty.isoMk _ ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app y))
                (Iso.refl _)
                (by
                  simp only [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan, eqv]
                  simp [CatCommSq.iso, Cat.Hom.toNatIso]
                  let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := y
                  change (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app y' ≫
                      𝟙 _ ≫
                        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map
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
              · apply ObjectProperty.hom_ext
                exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k
              · change ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k ≫ 𝟙 _ =
                  𝟙 _ ≫ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k
                rw [Category.comp_id, Category.id_comp]) }
    refine ⟨R, ?_⟩
    have hto : R.toBase = 𝟙 (yoneda.obj T) := by
      ext b x
      rfl
    rw [hto, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.MorphismProperty.relative_map (f := 𝟙 T) inferInstance

end HodgeAtoms.Stack
