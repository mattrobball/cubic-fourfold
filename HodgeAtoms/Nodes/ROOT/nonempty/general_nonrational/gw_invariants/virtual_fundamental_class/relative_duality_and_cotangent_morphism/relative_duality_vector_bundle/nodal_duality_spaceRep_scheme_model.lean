module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

@[blueprint "nodal_duality_spaceRep_scheme_model"]
theorem existsSchemeModelSquare
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) S)
    (R : SpaceRep f t) (C : Scheme.{u})
    (hC : Nonempty (R.space ≅ yoneda.obj C)) :
    ∃ (k : StackInGroupoids.Hom (schemeStack C) X) (q : C ⟶ T),
      Nonempty (Square[(schemeStack C).toSchPseudofunctor;
        k, schemeStackMap q; f, t]) := by
  obtain ⟨e⟩ := hC
  let η : (schemeStack C).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom e.symm.hom
  let Φ : (schemeStack C).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f t :=
    η ≫ R.bicategoricalEquivalence.hom
  let k : StackInGroupoids.Hom (schemeStack C) X :=
    Φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
  let q : C ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have hηequiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((η.app b).toFunctor).IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj C).obj b ≃ R.space.obj b := (e.symm.app b).toEquiv
    have hsub : ∀ {P : SchemePresheaf.{u}}
        {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩}
        (p q : x ⟶ y), p = q := by
      intro P x y p q
      rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
    exact
      { faithful := ⟨fun {_ _} _ _ _ => hsub _ _⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq R.space (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, hsub _ _⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  have hΦequiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((Φ.app b).toFunctor).IsEquivalence := by
    intro b
    haveI := hηequiv b
    haveI : ((R.bicategoricalEquivalence.hom.app b).toFunctor).IsEquivalence :=
      R.bicategoricalEquivalence.isEquivalence_hom_app b
    exact inferInstanceAs
      (((η.app b).toFunctor ⋙
        (R.bicategoricalEquivalence.hom.app b).toFunctor).IsEquivalence)
  have hiso_snd : Φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t ≅
      schemeStackMap q := by
    refine (CategoryTheory.Bicategory.associator η R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) ≪≫ ?_
    refine (CategoryTheory.Bicategory.whiskerLeftIso η
      R.bicategoricalEquivalenceToBase) ≪≫ ?_
    refine (CategoryTheory.Pseudofunctor.ofPresheafMapComp e.inv R.toBase).symm ≪≫ ?_
    refine eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map_preimage (e.inv ≫ R.toBase)).symm) ≪≫ ?_
    exact eqToIso (schemeStackMap_def q).symm
  let comm0 :
      (show (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor from k) ≫
        (show X.toSchPseudofunctor ⟶ S.toSchPseudofunctor from f) ≅
      (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
          Φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ≫
        (show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from t) :=
    (((CategoryTheory.Bicategory.associator Φ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) f) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso Φ
        (TauCeti.Stack.twoFiberProduct.iso f t))) ≪≫
        (CategoryTheory.Bicategory.associator Φ
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) t).symm)
  let hcomm :
      (show (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor from k) ≫
        (show X.toSchPseudofunctor ⟶ S.toSchPseudofunctor from f) ≅
      (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
          schemeStackMap q) ≫
        (show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from t) :=
    comm0 ≪≫ CategoryTheory.Bicategory.whiskerRightIso hiso_snd
      (show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from t)
  have hcomm_def : hcomm = comm0 ≪≫ CategoryTheory.Bicategory.whiskerRightIso hiso_snd
      (show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from t) := rfl
  have hcomm0_def : comm0 =
      (((CategoryTheory.Bicategory.associator Φ
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) f) ≪≫
        (CategoryTheory.Bicategory.whiskerLeftIso Φ
          (TauCeti.Stack.twoFiberProduct.iso f t))) ≪≫
          (CategoryTheory.Bicategory.associator Φ
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) t).symm) := rfl
  let Q : HodgeAtoms.Stack.TwoCartesianSquare f t := {
    isGroupoidValued_source := X.isGroupoid
    isGroupoidValued_target := S.isGroupoid
    isGroupoidValued_base := (schemeStack T).isGroupoid
    apex := (schemeStack C).toSchPseudofunctor
    fst := k
    snd := (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
      schemeStackMap q)
    comm := hcomm
    isEquivalence := fun b => by
      haveI := hΦequiv ⟨b⟩
      have hsubT : ∀ {x y : ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)}
          (p q : x ⟶ y), p = q := by
        intro x y p q
        rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
      refine Functor.isEquivalence_of_iso (F := (Φ.app ⟨b⟩).toFunctor) ?_
      refine NatIso.ofComponents (fun x =>
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _)
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hiso_snd ⟨b⟩)).app x)
          ?_) ?_
      · rw [hcomm_def, hcomm0_def]
        simp only [CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom]
        erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, Iso.refl_hom,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
        simp only [Iso.trans_hom, CategoryTheory.Bicategory.whiskerLeftIso_hom,
          CategoryTheory.Bicategory.whiskerRightIso_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.Hom.isoMk_hom, CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom,
          CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
          Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        simp [Cat.associator_hom_app, Cat.associator_inv_app]
        erw [CategoryTheory.Category.id_comp]
        rfl
      · intro x y φ
        have hxy : x = y := by
          obtain ⟨⟨x⟩⟩ := x; obtain ⟨⟨y⟩⟩ := y
          cases φ with | mk φ => cases φ; rfl
        subst hxy
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · show ((Φ.app ⟨b⟩).toFunctor.map φ).fst ≫ (Iso.refl _).hom =
            (Iso.refl _).hom ≫ (k.app ⟨b⟩).toFunctor.map φ
          simp only [Iso.refl_hom, CategoryTheory.Category.comp_id,
            CategoryTheory.Category.id_comp]
          rfl
        · simp only [CategoryTheory.Limits.CategoricalPullback.comp_snd,
            CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd]
          exact hsubT _ _ }
  exact ⟨k, q, ⟨HodgeAtoms.Stack.TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl⟩⟩

end HodgeAtoms
