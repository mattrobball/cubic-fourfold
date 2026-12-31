module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_target_data_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The hom of a bicategory equivalence of stacks in groupoids on schemes is
representable by algebraic spaces with the étale property, when both sides are
groupoid valued. -/
@[blueprint "equivalence_hom_repr_etale"]
theorem equivalenceHom_reprEtale {B B' : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence B B') (hB : IsGroupoidValued B)
    (hB' : IsGroupoidValued B') :
    IsRepresentableWith (HoldsViaSome @Etale) e.hom := by
  -- The identity of B' is represented by the test scheme, with étale (in fact
  -- identity) projection. Precomposition with e, then the right unitor, gives e.hom.
  have hId : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 B') := by
    refine ⟨hB', hB', fun T t => ?_⟩
    let idB : B'.StrongTrans B' := 𝟙 B'
    let eqv (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (idB.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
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
    let R : SpaceRep idB t :=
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
            Equivalence
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩)
              (Limits.CategoricalPullback (idB.app ⟨b⟩).toFunctor
                (t.app ⟨b⟩).toFunctor)).isEquivalence_functor
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun y =>
              Limits.CategoricalPullback.mkIso
                ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app y)
                (Iso.refl _)
                (by
                  simp only [TauCeti.Stack.twoFiberProduct.map, eqv, idB]
                  simp [Cat.Hom.toNatIso]
                  let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := y
                  change (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app y' ≫
                      𝟙 _ ≫
                        (B'.map u.toLoc).toFunctor.map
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
              · change
                  ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map
                    u.toLoc).toFunctor.map k ≫ 𝟙 _ =
                  𝟙 _ ≫
                    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map
                      u.toLoc).toFunctor.map k
                rw [Category.comp_id, Category.id_comp]) }
    refine ⟨R, ?_⟩
    have htoBase : R.toBase = 𝟙 (yoneda.obj T) := by
      ext b x
      rfl
    rw [htoBase]
    refine ⟨⟨T, 𝟙 (yoneda.obj T),
      TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
      simp
    rw [hid]
    exact inferInstanceAs (Etale (𝟙 T))
  obtain ⟨_, hG, hR⟩ :=
    isRepresentableWith_of_iso (Pseudofunctor.StrongTrans.rightUnitor e.hom)
      (IsRepresentableWith.comp_equivalence e hId)
  exact ⟨hB, hG, hR⟩

end HodgeAtoms.Stack
