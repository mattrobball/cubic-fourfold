module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.of_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.sep_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.proper_projection.separated_scheme_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.canonical_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.proper_projection.representation_transport
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The structure map to the base of the object obtained by restricting a chart along a scheme
morphism is the composite of that morphism with the structure map at the identity. -/
private theorem str_obj_comp {B : Scheme.{u}} (𝒳 : StackOver B) {U Z : Scheme.{u}} (f : Z ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor) :
    𝒳.str ((p.app (.mk (op Z))).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) =
      f ≫ 𝒳.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
  let idU : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
  let m₁ := (𝒳.toBase.app ⟨op Z⟩).toFunctor.map ((p.naturality f.op.toLoc).hom.toNatTrans.app idU)
  let m₂ := (𝒳.toBase.naturality f.op.toLoc).hom.toNatTrans.app
    ((p.app ⟨op U⟩).toFunctor.obj idU)
  exact (hom_eq (yoneda.obj B) (m₁ ≫ m₂)).trans (pt_map (yoneda.obj B) f _)

/-- Pulling a chart of `𝒴` back along a representable finite morphism `ν : 𝒳 → 𝒴` over `B`
gives a scheme finite over the chart scheme with a chart of `𝒳` of the same representable
property, whose structure map to `B` factors through the chart structure map via the finite
morphism. -/
private theorem exists_pullback_atlas {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (ν : StackOver.Hom 𝒳 𝒴)
    (hν : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left)
    {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ U) (p' : StackInGroupoids.Hom (schemeStack Z) 𝒳.X),
      IsFinite f ∧
      (∀ {P : BaseHomProperty.{u}}, IsRepresentableWith P p → IsRepresentableWith P p') ∧
      𝒳.str ((p'.app (.mk (op Z))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩)) =
        f ≫ 𝒴.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
  obtain ⟨R, hR⟩ := hν.2.2 U p
  obtain ⟨Z, T', f', hf', ⟨eArr⟩⟩ := hR
  let eR : yoneda.obj Z ≅ R.space := asIso eArr.hom.left
  let gU : T' ⟶ U := yoneda.preimage eArr.hom.right
  have hgU : yoneda.map gU = eArr.hom.right := yoneda.map_preimage _
  have hgUiso : IsIso gU := by
    refine ⟨yoneda.preimage eArr.inv.right, ?_, ?_⟩
    · apply yoneda.map_injective
      simp only [Functor.map_comp, hgU, yoneda.map_preimage, yoneda.map_id]
      have h := congrArg (fun φ : Arrow.mk (yoneda.map f') ⟶ Arrow.mk (yoneda.map f') => φ.right)
        eArr.hom_inv_id
      simpa using h
    · apply yoneda.map_injective
      simp only [Functor.map_comp, hgU, yoneda.map_preimage, yoneda.map_id]
      have h := congrArg (fun φ : Arrow.mk R.toBase ⟶ Arrow.mk R.toBase => φ.right)
        eArr.inv_hom_id
      simpa using h
  let f : Z ⟶ U := f' ≫ gU
  have hf : IsFinite f := by
    haveI : IsFinite f' := hf'
    haveI : IsFinite gU := inferInstance
    infer_instance
  have he : eR.hom ≫ R.toBase = yoneda.map f := by
    have hw := eArr.hom.w
    rw [show eArr.hom.right = yoneda.map gU from (yoneda.map_preimage _).symm] at hw
    exact hw.trans (by simp [f, Functor.map_comp])
  let φ0 := R.bicategoricalEquivalence.hom.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left p)
  let eBicat : Bicategory.Equivalence
      (schemeStack Z).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := by
    let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eR.hom
    let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eR.inv
    let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)) ≅
        mapHom ≫ mapInv :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eR.inv.app b.as (eR.hom.app b.as s.down.as) = s.down.as := by simp
            exact h.symm)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    let counit : mapInv ≫ mapHom ≅
        𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eR.hom.app b.as (eR.inv.app b.as s.down.as) = s.down.as := by simp
            exact h)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  let p' : StackInGroupoids.Hom (schemeStack Z) 𝒳.X := eBicat.hom.vcomp φ0
  have hp' : ∀ {P : BaseHomProperty.{u}}, IsRepresentableWith P p →
      IsRepresentableWith P p' := fun {P} hp =>
    IsRepresentableWith.comp_equivalence eBicat
      (R.firstProjection_isRepresentableWith hν.1 hp)
  refine ⟨Z, f, p', hf, hp', ?_⟩
  -- The structure map of the pulled-back chart at `𝟙 Z`.
  let r : R.space.obj (op Z) := eR.hom.app (op Z) (𝟙 Z)
  have hcomp : (p'.app ⟨op Z⟩).toFunctor.obj
        (show (schemeStack Z).toSchPseudofunctor.obj (.mk (op Z)) from ⟨⟨𝟙 Z⟩⟩) =
      (R.objOf r).fst := rfl
  have hto : R.toBase.app (op Z) r = f := by
    have h1 : ((eR.hom ≫ R.toBase).app (op Z)) (𝟙 Z) = f := by
      rw [he]
      simp
    exact h1
  have hobj : Pseudofunctor.ofPresheaf.objEquiv (op Z)
      (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) = f := by
    show Pseudofunctor.ofPresheaf.objEquiv (op Z)
        (((Pseudofunctor.ofPresheaf (yoneda.obj U)).map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = f
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
      f.op.toLoc (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).trans
      (by show f ≫ (𝟙 U) = f; exact Category.comp_id f)
  have hsnd : (R.objOf r).snd =
      (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op Z)).injective
    rw [← SpaceRep.toBase_app R (op Z) r, hto, hobj]
  have hiso : (ν.left.app ⟨op Z⟩).toFunctor.obj
        ((p'.app ⟨op Z⟩).toFunctor.obj
          (show (schemeStack Z).toSchPseudofunctor.obj (.mk (op Z)) from ⟨⟨𝟙 Z⟩⟩)) ≅
      (p.app ⟨op Z⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) :=
    hcomp.symm ▸ hsnd.symm ▸ (R.objOf r).iso
  calc 𝒳.str ((p'.app (.mk (op Z))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩))
      = 𝒴.str ((ν.left.app (.mk (op Z))).toFunctor.obj
          ((p'.app (.mk (op Z))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩))) :=
        (ν.str_app Z _).symm
    _ = 𝒴.str ((p.app (.mk (op Z))).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
        hom_eq (yoneda.obj B) ((𝒴.toBase.app ⟨op Z⟩).toFunctor.mapIso hiso).hom
    _ = f ≫ 𝒴.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
        str_obj_comp 𝒴 f p

/-- Representations of the same pair of maps, up to isomorphisms of the maps, have isomorphic
relative Isom spaces over the test scheme. -/
private theorem exists_isomSpace_iso_of_iso {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b a' b' : (schemeStack T).toSchPseudofunctor ⟶ G} (α : a ≅ a') (β : b ≅ b')
    (R : SpaceRep a b) (S : SpaceRep a' b') :
    ∃ e : R.isomSpace ≅ S.isomSpace, e.hom ≫ S.isomToBase = R.isomToBase := by
  let eAtA (s : Scheme.{u}ᵒᵖ) : (a.app ⟨s⟩).toFunctor ≅ (a'.app ⟨s⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨s⟩)
  let eAtB (s : Scheme.{u}ᵒᵖ) : (b.app ⟨s⟩).toFunctor ≅ (b'.app ⟨s⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨s⟩)
  let Fmap (s : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨s⟩).toFunctor (b'.app ⟨s⟩).toFunctor := {
    obj := fun c => ⟨c.fst, c.snd, (eAtA s).symm.app c.fst ≪≫ c.iso ≪≫ (eAtB s).app c.snd⟩
    map := fun {c₁ c₂} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc (a'.app ⟨s⟩).toFunctor.map φ.fst ≫
            ((eAtA s).symm.app c₂.fst).hom ≫ c₂.iso.hom ≫ ((eAtB s).app c₂.snd).hom =
          ((eAtA s).symm.app c₁.fst).hom ≫ (a.app ⟨s⟩).toFunctor.map φ.fst ≫
            c₂.iso.hom ≫ ((eAtB s).app c₂.snd).hom := by
            simpa [Category.assoc, Iso.app_hom] using
              congrArg (fun q => q ≫ (c₂.iso.hom ≫ ((eAtB s).app c₂.snd).hom))
                ((eAtA s).symm.hom.naturality φ.fst)
        _ = (((eAtA s).symm.app c₁.fst).hom ≫ c₁.iso.hom ≫
              ((eAtB s).app c₁.snd).hom) ≫ (b'.app ⟨s⟩).toFunctor.map φ.snd := by
            calc _ = ((eAtA s).symm.app c₁.fst).hom ≫
                    ((a.app ⟨s⟩).toFunctor.map φ.fst ≫ c₂.iso.hom) ≫
                      ((eAtB s).app c₂.snd).hom := by
                    simp only [Category.assoc]
              _ = ((eAtA s).symm.app c₁.fst).hom ≫
                    (c₁.iso.hom ≫ (b.app ⟨s⟩).toFunctor.map φ.snd) ≫
                      ((eAtB s).app c₂.snd).hom := by
                    rw [φ.w]
              _ = ((eAtA s).symm.app c₁.fst).hom ≫ c₁.iso.hom ≫
                    (b.app ⟨s⟩).toFunctor.map φ.snd ≫ ((eAtB s).app c₂.snd).hom := by
                    simp only [Category.assoc]
              _ = (((eAtA s).symm.app c₁.fst).hom ≫ c₁.iso.hom ≫
                    ((eAtB s).app c₁.snd).hom) ≫ (b'.app ⟨s⟩).toFunctor.map φ.snd := by
                    rw [show (b.app ⟨s⟩).toFunctor.map φ.snd ≫ ((eAtB s).app c₂.snd).hom =
                        ((eAtB s).app c₁.snd).hom ≫ (b'.app ⟨s⟩).toFunctor.map φ.snd from
                      (eAtB s).hom.naturality φ.snd]
                    simp only [Category.assoc]
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  let Gmap (s : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨s⟩).toFunctor (b'.app ⟨s⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor := {
    obj := fun c => ⟨c.fst, c.snd, (eAtA s).app c.fst ≪≫ c.iso ≪≫ (eAtB s).symm.app c.snd⟩
    map := fun {c₁ c₂} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc (a.app ⟨s⟩).toFunctor.map φ.fst ≫
            ((eAtA s).app c₂.fst).hom ≫ c₂.iso.hom ≫ ((eAtB s).symm.app c₂.snd).hom =
          ((eAtA s).app c₁.fst).hom ≫ (a'.app ⟨s⟩).toFunctor.map φ.fst ≫
            c₂.iso.hom ≫ ((eAtB s).symm.app c₂.snd).hom := by
            simpa [Category.assoc, Iso.app_hom] using
              congrArg (fun q => q ≫ (c₂.iso.hom ≫ ((eAtB s).symm.app c₂.snd).hom))
                ((eAtA s).hom.naturality φ.fst)
        _ = (((eAtA s).app c₁.fst).hom ≫ c₁.iso.hom ≫
              ((eAtB s).symm.app c₁.snd).hom) ≫ (b.app ⟨s⟩).toFunctor.map φ.snd := by
            calc _ = ((eAtA s).app c₁.fst).hom ≫
                    ((a'.app ⟨s⟩).toFunctor.map φ.fst ≫ c₂.iso.hom) ≫
                      ((eAtB s).symm.app c₂.snd).hom := by
                    simp only [Category.assoc]
              _ = ((eAtA s).app c₁.fst).hom ≫
                    (c₁.iso.hom ≫ (b'.app ⟨s⟩).toFunctor.map φ.snd) ≫
                      ((eAtB s).symm.app c₂.snd).hom := by
                    rw [φ.w]
              _ = ((eAtA s).app c₁.fst).hom ≫ c₁.iso.hom ≫
                    (b'.app ⟨s⟩).toFunctor.map φ.snd ≫ ((eAtB s).symm.app c₂.snd).hom := by
                    simp only [Category.assoc]
              _ = (((eAtA s).app c₁.fst).hom ≫ c₁.iso.hom ≫
                    ((eAtB s).symm.app c₁.snd).hom) ≫ (b.app ⟨s⟩).toFunctor.map φ.snd := by
                    rw [show (b'.app ⟨s⟩).toFunctor.map φ.snd ≫ ((eAtB s).symm.app c₂.snd).hom =
                        ((eAtB s).symm.app c₁.snd).hom ≫ (b.app ⟨s⟩).toFunctor.map φ.snd from
                      (eAtB s).symm.hom.naturality φ.snd]
                    simp only [Category.assoc]
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  have hRrest : ∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s') (x : R.space.obj s),
      Nonempty (R.objOf (R.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
    intro s s' v x
    apply (R.pointOf_eq_iff).1
    calc R.pointOf (R.objOf (R.space.map v x)) = R.space.map v x :=
          R.pointOf_objOf _
      _ = R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
          rw [R.pointOf_restrict, R.pointOf_objOf]
  have hSrest : ∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s') (x : S.space.obj s),
      Nonempty (S.objOf (S.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj (S.objOf x)) := by
    intro s s' v x
    apply (S.pointOf_eq_iff).1
    calc S.pointOf (S.objOf (S.space.map v x)) = S.space.map v x :=
          S.pointOf_objOf _
      _ = S.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj (S.objOf x)) := by
          rw [S.pointOf_restrict, S.pointOf_objOf]
  have hNatF : ∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
      (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor),
      Nonempty ((Fmap s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((Fmap s).obj c)) := by
    intro s s' v c
    have hmodA := congrArg (fun η => η.toNatTrans.app c.fst) (α.inv.as.naturality v.toLoc)
    dsimp at hmodA
    have hmodA' : (eAtA s').inv.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
        (a.naturality v.toLoc).hom.toNatTrans.app c.fst =
      (a'.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        (G.map v.toLoc).toFunctor.map ((eAtA s).inv.app c.fst) := by
      simpa only [eAtA, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] using hmodA
    have hmodB := congrArg (fun η => η.toNatTrans.app c.snd) (β.hom.as.naturality v.toLoc)
    dsimp at hmodB
    have hmodB' : (eAtB s').hom.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd) ≫
        (b'.naturality v.toLoc).hom.toNatTrans.app c.snd =
      (b.naturality v.toLoc).hom.toNatTrans.app c.snd ≫
        (G.map v.toLoc).toFunctor.map ((eAtB s).hom.app c.snd) := by
      simpa only [eAtB, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hmodB
    have hmodB'' : (G.map v.toLoc).toFunctor.map ((eAtB s).hom.app c.snd) ≫
        (b'.naturality v.toLoc).inv.toNatTrans.app c.snd =
      (b.naturality v.toLoc).inv.toNatTrans.app c.snd ≫
        (eAtB s').hom.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd) := by
      apply (cancel_mono ((b'.naturality v.toLoc).hom.toNatTrans.app c.snd)).mp
      calc ((G.map v.toLoc).toFunctor.map ((eAtB s).hom.app c.snd) ≫
              (b'.naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
            (b'.naturality v.toLoc).hom.toNatTrans.app c.snd
          = (G.map v.toLoc).toFunctor.map ((eAtB s).hom.app c.snd) := by
            simp [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
        _ = ((b.naturality v.toLoc).inv.toNatTrans.app c.snd ≫
              (eAtB s').hom.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd)) ≫
            (b'.naturality v.toLoc).hom.toNatTrans.app c.snd := by
            rw [Category.assoc, hmodB', ← Category.assoc,
              Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    change (a'.app ⟨s'⟩).toFunctor.map
          (𝟙 (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst)) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((Fmap s).obj c)).iso.hom =
      ((Fmap s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c)).iso.hom ≫
        (b'.app ⟨s'⟩).toFunctor.map
          (𝟙 (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd))
    have hmap_a' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj
          ((Fmap s).obj c)).iso.hom =
        (a'.naturality v.toLoc).hom.toNatTrans.app ((Fmap s).obj c).fst ≫
          (G.map v.toLoc).toFunctor.map ((Fmap s).obj c).iso.hom ≫
            (b'.naturality v.toLoc).inv.toNatTrans.app ((Fmap s).obj c).snd :=
      twoFibreProduct_map_obj_iso_hom (f := a') (g := b') v ((Fmap s).obj c)
    have hmap_a : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).iso.hom =
        (a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map v.toLoc).toFunctor.map c.iso.hom ≫
            (b.naturality v.toLoc).inv.toNatTrans.app c.snd :=
      twoFibreProduct_map_obj_iso_hom (f := a) (g := b) v c
    have hLeftId := congrArg
      (fun q => q ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj
        ((Fmap s).obj c)).iso.hom)
      ((a'.app ⟨s'⟩).toFunctor.map_id _)
    have hRightId := congrArg
      (fun q => ((Fmap s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c)).iso.hom ≫ q)
      ((b'.app ⟨s'⟩).toFunctor.map_id _)
    refine hLeftId.trans ((CategoryTheory.Category.id_comp _).trans
      (Eq.trans ?_ ((CategoryTheory.Category.comp_id _).symm.trans hRightId.symm)))
    rw [hmap_a']
    simp only [Fmap, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
      Category.assoc]
    rw [hmap_a]
    have hmodComp := congrArg (fun q => q ≫ ((G.map v.toLoc).toFunctor.map c.iso.hom ≫
      (G.map v.toLoc).toFunctor.map ((eAtB s).hom.app c.snd) ≫
        (b'.naturality v.toLoc).inv.toNatTrans.app c.snd)) hmodA'.symm
    simp only [Category.assoc] at hmodComp
    rw [hmodComp]
    exact (congrArg (fun q => (eAtA s').inv.app
        (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
      ((a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        ((G.map v.toLoc).toFunctor.map c.iso.hom ≫ q))) hmodB'').trans (by
      rw [← CategoryTheory.Category.assoc ((a.naturality v.toLoc).hom.toNatTrans.app c.fst)
          ((G.map v.toLoc).toFunctor.map c.iso.hom)
          ((b.naturality v.toLoc).inv.toNatTrans.app c.snd ≫
            (eAtB s').hom.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd)),
        ← CategoryTheory.Category.assoc (((a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (G.map v.toLoc).toFunctor.map c.iso.hom))
          ((b.naturality v.toLoc).inv.toNatTrans.app c.snd)
          (((eAtB s').hom.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.snd))),
        CategoryTheory.Category.assoc ((a.naturality v.toLoc).hom.toNatTrans.app c.fst)
          ((G.map v.toLoc).toFunctor.map c.iso.hom)
          ((b.naturality v.toLoc).inv.toNatTrans.app c.snd)]
      try rfl)
  -- The inverse transport on fibres and its compatibility with restriction.
  have hGF : ∀ (s : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor),
      Nonempty ((Gmap s).obj ((Fmap s).obj c) ≅ c) := by
    intro s c
    have hhomA : ((eAtA s).app c.fst).hom ≫ ((eAtA s).symm.app c.fst).hom = 𝟙 _ := by
      simpa [eAtA] using
        Cat.Hom.hom_inv_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp α ⟨s⟩) c.fst
    have hhomB : ((eAtB s).symm.app c.snd).hom ≫ ((eAtB s).app c.snd).hom = 𝟙 _ := by
      simpa [eAtB] using
        Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp β ⟨s⟩) c.snd
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp [Gmap, Fmap, CategoryTheory.Category.assoc, hhomA, hhomB]
  have hFG : ∀ (s : Scheme.{u}ᵒᵖ)
      (c' : CategoricalPullback (a'.app ⟨s⟩).toFunctor (b'.app ⟨s⟩).toFunctor),
      Nonempty ((Fmap s).obj ((Gmap s).obj c') ≅ c') := by
    intro s c'
    have hhomA : ((eAtA s).symm.app c'.fst).hom ≫ ((eAtA s).app c'.fst).hom = 𝟙 _ := by
      simpa [eAtA] using
        Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp α ⟨s⟩) c'.fst
    have hhomB : ((eAtB s).app c'.snd).hom ≫ ((eAtB s).symm.app c'.snd).hom = 𝟙 _ := by
      simpa [eAtB] using
        Cat.Hom.hom_inv_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp β ⟨s⟩) c'.snd
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp [Fmap, Gmap, CategoryTheory.Category.assoc, hhomA, hhomB]
  have hNatG : ∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
      (c' : CategoricalPullback (a'.app ⟨s⟩).toFunctor (b'.app ⟨s⟩).toFunctor),
      Nonempty ((Gmap s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj c') ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj ((Gmap s).obj c')) := by
    intro s s' v c'
    obtain ⟨eFG⟩ := hFG s c'
    obtain ⟨e1⟩ := hNatF v ((Gmap s).obj c')
    obtain ⟨e2⟩ := hGF s' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj ((Gmap s).obj c'))
    exact ⟨(Gmap s').mapIso ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).mapIso eFG).symm ≪≫
      (Gmap s').mapIso e1.symm ≪≫ e2⟩
  -- The induced maps on representing spaces.
  have hexmap : ∀ {a b a' b' : (schemeStack T).toSchPseudofunctor ⟶ G},
      ∀ (R : SpaceRep a b) (S : SpaceRep a' b'),
      (F : ∀ (s : Scheme.{u}ᵒᵖ), CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨s⟩).toFunctor (b'.app ⟨s⟩).toFunctor) →
      (∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
        (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor),
        Nonempty ((F s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((F s).obj c))) →
      (hFfst : ∀ (s : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor),
        ((F s).obj c).fst = c.fst) →
      (hFsnd : ∀ (s : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor),
        ((F s).obj c).snd = c.snd) →
      ∃ φ : R.space ⟶ S.space, (∀ s x, φ.app s x = S.pointOf ((F s).obj (R.objOf x))) ∧
        φ ≫ S.toSource = R.toSource ∧ φ ≫ S.toBase = R.toBase := by
    intro a b a' b' R S F hNat hFfst hFsnd
    have hRrest' : ∀ {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s') (x : R.space.obj s),
        Nonempty (R.objOf (R.space.map v x) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
      intro s s' v x
      apply (R.pointOf_eq_iff).1
      calc R.pointOf (R.objOf (R.space.map v x)) = R.space.map v x :=
            R.pointOf_objOf _
        _ = R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
            rw [R.pointOf_restrict, R.pointOf_objOf]
    refine ⟨{ app := fun s => TypeCat.ofHom fun x => S.pointOf ((F s).obj (R.objOf x))
              naturality := fun {s s'} v => by
                ext x
                show S.pointOf ((F s').obj (R.objOf (R.space.map v x))) =
                  S.space.map v (S.pointOf ((F s).obj (R.objOf x)))
                rw [← S.pointOf_restrict]
                apply (S.pointOf_eq_iff).2
                obtain ⟨e1⟩ := hRrest' v x
                obtain ⟨e2⟩ := hNat v (R.objOf x)
                exact ⟨(F s').mapIso e1 ≪≫ e2⟩ }, fun s x => rfl, ?_, ?_⟩
    · ext s x
      show S.toSource.app s (S.pointOf ((F s).obj (R.objOf x))) = R.toSource.app s x
      rw [SpaceRep.toSource_app, SpaceRep.toSource_app]
      obtain ⟨e⟩ := (S.pointOf_eq_iff).mp (S.pointOf_objOf (S.pointOf ((F s).obj (R.objOf x))))
      show pt (yoneda.obj T) ((S.objOf (S.pointOf ((F s).obj (R.objOf x)))).fst) =
        pt (yoneda.obj T) ((R.objOf x).fst)
      rw [← hFfst]
      exact hom_eq (yoneda.obj T) e.hom.fst
    · ext s x
      show S.toBase.app s (S.pointOf ((F s).obj (R.objOf x))) = R.toBase.app s x
      rw [SpaceRep.toBase_app, SpaceRep.toBase_app]
      obtain ⟨e⟩ := (S.pointOf_eq_iff).mp (S.pointOf_objOf (S.pointOf ((F s).obj (R.objOf x))))
      show pt (yoneda.obj T) ((S.objOf (S.pointOf ((F s).obj (R.objOf x)))).snd) =
        pt (yoneda.obj T) ((R.objOf x).snd)
      rw [← hFsnd]
      exact hom_eq (yoneda.obj T) e.hom.snd
  obtain ⟨φ, hφapp, hφsrc, hφbase⟩ := hexmap R S Fmap hNatF (fun s c => rfl) (fun s c => rfl)
  obtain ⟨ψ, hψapp, hψsrc, hψbase⟩ := hexmap S R Gmap hNatG (fun s c => rfl) (fun s c => rfl)
  have hφψ : φ ≫ ψ = 𝟙 R.space := by
    ext s x
    show ψ.app s (φ.app s x) = x
    rw [hφapp, hψapp]
    calc R.pointOf ((Gmap s).obj (S.objOf (S.pointOf ((Fmap s).obj (R.objOf x))))) =
          R.pointOf ((Gmap s).obj ((Fmap s).obj (R.objOf x))) := by
          apply (R.pointOf_eq_iff).2
          obtain ⟨e⟩ := (S.pointOf_eq_iff).mp (S.pointOf_objOf (S.pointOf ((Fmap s).obj (R.objOf x))))
          exact ⟨(Gmap s).mapIso e⟩
      _ = R.pointOf (R.objOf x) := by
          apply (R.pointOf_eq_iff).2
          obtain ⟨e⟩ := hGF s (R.objOf x)
          exact ⟨e⟩
      _ = x := R.pointOf_objOf x
  have hψφ : ψ ≫ φ = 𝟙 S.space := by
    ext s x
    show φ.app s (ψ.app s x) = x
    rw [hψapp, hφapp]
    calc S.pointOf ((Fmap s).obj (R.objOf (R.pointOf ((Gmap s).obj (S.objOf x))))) =
          S.pointOf ((Fmap s).obj ((Gmap s).obj (S.objOf x))) := by
          apply (S.pointOf_eq_iff).2
          obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf ((Gmap s).obj (S.objOf x))))
          exact ⟨(Fmap s).mapIso e⟩
      _ = S.pointOf (S.objOf x) := by
          apply (S.pointOf_eq_iff).2
          obtain ⟨e⟩ := hFG s (S.objOf x)
          exact ⟨e⟩
      _ = x := S.pointOf_objOf x
  let φi : R.isomSpace ⟶ S.isomSpace :=
    equalizer.lift (equalizer.ι R.toSource R.toBase ≫ φ)
      ((CategoryTheory.Category.assoc _ _ _).trans
        ((congrArg (fun q => equalizer.ι R.toSource R.toBase ≫ q) hφsrc).trans
          ((equalizer.condition R.toSource R.toBase).trans
            ((congrArg (fun q => equalizer.ι R.toSource R.toBase ≫ q) hφbase).symm.trans
              (CategoryTheory.Category.assoc _ _ _).symm))))
  let ψi : S.isomSpace ⟶ R.isomSpace :=
    equalizer.lift (equalizer.ι S.toSource S.toBase ≫ ψ)
      ((CategoryTheory.Category.assoc _ _ _).trans
        ((congrArg (fun q => equalizer.ι S.toSource S.toBase ≫ q) hψsrc).trans
          ((equalizer.condition S.toSource S.toBase).trans
            ((congrArg (fun q => equalizer.ι S.toSource S.toBase ≫ q) hψbase).symm.trans
              (CategoryTheory.Category.assoc _ _ _).symm))))
  refine ⟨⟨φi, ψi, ?_, ?_⟩, ?_⟩
  · apply equalizer.hom_ext
    exact (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (fun q => φi ≫ q) (equalizer.lift_ι _ _)).trans
        ((CategoryTheory.Category.assoc _ _ _).symm.trans
          ((congrArg (fun q => q ≫ ψ) (equalizer.lift_ι _ _)).trans
            ((CategoryTheory.Category.assoc _ _ _).trans
              ((congrArg _ hφψ).trans
                ((CategoryTheory.Category.comp_id _).trans
                  (CategoryTheory.Category.id_comp _).symm))))))
  · apply equalizer.hom_ext
    exact (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (fun q => ψi ≫ q) (equalizer.lift_ι _ _)).trans
        ((CategoryTheory.Category.assoc _ _ _).symm.trans
          ((congrArg (fun q => q ≫ φ) (equalizer.lift_ι _ _)).trans
            ((CategoryTheory.Category.assoc _ _ _).trans
              ((congrArg _ hψφ).trans
                ((CategoryTheory.Category.comp_id _).trans
                  (CategoryTheory.Category.id_comp _).symm))))))
  · exact ((CategoryTheory.Category.assoc _ _ _).symm.trans
      (congrArg (fun q => q ≫ S.toBase) (equalizer.lift_ι _ _))).trans
      ((CategoryTheory.Category.assoc _ _ _).trans
        (congrArg (fun q => equalizer.ι R.toSource R.toBase ≫ q) hφbase))

/-- Properness of the projection transfers between two representations of the same base change. -/
private theorem isProperHom_toBase_of_spaceRep_eq {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R₁ R₂ : SpaceRep f t)
    (h : IsProperHom R₁.toBase) : IsProperHom R₂.toBase := by
  have hex : ∀ {R S : SpaceRep f t}, ∃ φ : R.space ⟶ S.space, φ ≫ S.toBase = R.toBase ∧
      ∀ b x, φ.app b x = S.pointOf (R.objOf x) := by
    intro R S
    have hR : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : R.space.obj b),
        Nonempty (R.objOf (R.space.map v x) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf x)) := by
      intro b b' v x
      apply (R.pointOf_eq_iff).1
      calc R.pointOf (R.objOf (R.space.map v x)) = R.space.map v x :=
            R.pointOf_objOf _
        _ = R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf x)) := by
            rw [R.pointOf_restrict, R.pointOf_objOf]
    refine ⟨{ app := fun b => TypeCat.ofHom fun x => S.pointOf (R.objOf x)
              naturality := fun {b b'} v => by
                ext x
                show S.pointOf (R.objOf (R.space.map v x)) =
                  S.space.map v (S.pointOf (R.objOf x))
                rw [← S.pointOf_restrict]
                apply (S.pointOf_eq_iff).2
                obtain ⟨e⟩ := hR v x
                exact ⟨e⟩ }, ?_, fun b x => rfl⟩
    ext b x
    show S.toBase.app b (S.pointOf (R.objOf x)) = R.toBase.app b x
    rw [SpaceRep.toBase_app, SpaceRep.toBase_app]
    obtain ⟨e⟩ := (S.pointOf_eq_iff).mp (S.pointOf_objOf (S.pointOf (R.objOf x)))
    exact hom_eq (yoneda.obj T) e.hom.snd
  obtain ⟨φ, hφ, hφapp⟩ := hex (R := R₁) (S := R₂)
  obtain ⟨ψ, hψ, hψapp⟩ := hex (R := R₂) (S := R₁)
  have hcomp : ∀ {R S : SpaceRep f t} (φ : R.space ⟶ S.space) (ψ : S.space ⟶ R.space)
      (hφx : ∀ b x, φ.app b x = S.pointOf (R.objOf x))
      (hψx : ∀ b x, ψ.app b x = R.pointOf (S.objOf x)), φ ≫ ψ = 𝟙 R.space := by
    intro R S φ ψ hφx hψx
    ext b x
    show ψ.app b (φ.app b x) = x
    rw [hφx, hψx]
    calc R.pointOf (S.objOf (S.pointOf (R.objOf x))) =
          R.pointOf (R.objOf x) := by
          apply (R.pointOf_eq_iff).2
          obtain ⟨e2⟩ := (S.pointOf_eq_iff).mp (S.pointOf_objOf (S.pointOf (R.objOf x)))
          exact ⟨e2⟩
      _ = x := R.pointOf_objOf x
  have hφψ : φ ≫ ψ = 𝟙 R₁.space := hcomp φ ψ hφapp hψapp
  have hψφ : ψ ≫ φ = 𝟙 R₂.space := hcomp ψ φ hψapp hφapp
  exact (isProperHom_iff_of_iso ⟨φ, ψ, hφψ, hψφ⟩ hφ).mp h

/-- For two equal maps to a discrete scheme stack, the relative Isom space over the test scheme
is the identity: its structure map is an isomorphism. -/
private theorem isIso_isomToBase_of_eq {B T : Scheme.{u}}
    {c c' : (schemeStack T).toSchPseudofunctor.StrongTrans (schemeStack B).toSchPseudofunctor}
    (hc : c = c') (W : SpaceRep c c') : IsIso W.isomToBase := by
  obtain ⟨Wc, -⟩ := SpaceRep.iso_congr_point (P := fun _ _ _ => True) (eqToIso hc.symm) W trivial
  have hWc : IsIso Wc.isomToBase := by
    let c0 : CategoricalPullback (c.app ⟨op T⟩).toFunctor (c.app ⟨op T⟩).toFunctor :=
      ⟨(show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩),
        (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩), Iso.refl _⟩
    let s0 : Wc.space.obj (op T) := Wc.pointOf c0
    let k0 : yoneda.obj T ⟶ Wc.space := yonedaEquiv.symm s0
    have hobjOfk0 : ∀ {s : Scheme.{u}ᵒᵖ} (x : s.unop ⟶ T),
        Nonempty (Wc.objOf (k0.app s x) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c c x.op).obj c0) := by
      intro s x
      have hRrest : Nonempty (Wc.objOf (Wc.space.map x.op s0) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c c x.op).obj (Wc.objOf s0)) := by
        apply (Wc.pointOf_eq_iff).1
        calc Wc.pointOf (Wc.objOf (Wc.space.map x.op s0)) = Wc.space.map x.op s0 :=
              Wc.pointOf_objOf _
          _ = Wc.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c c x.op).obj
                (Wc.objOf s0)) := by
              rw [Wc.pointOf_restrict, Wc.pointOf_objOf]
      obtain ⟨e1⟩ := hRrest
      obtain ⟨e2⟩ := (Wc.pointOf_eq_iff).mp (Wc.pointOf_objOf s0)
      exact ⟨e1 ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c c x.op).mapIso e2⟩
    have hk_src : k0 ≫ Wc.toSource = k0 ≫ Wc.toBase := by
      ext s x
      show Wc.toSource.app s (k0.app s x) = Wc.toBase.app s (k0.app s x)
      rw [SpaceRep.toSource_app, SpaceRep.toBase_app]
      obtain ⟨e⟩ := hobjOfk0 x
      show pt (yoneda.obj T) ((Wc.objOf (k0.app s x)).fst) =
        pt (yoneda.obj T) ((Wc.objOf (k0.app s x)).snd)
      exact (hom_eq (yoneda.obj T) e.hom.fst).trans
        ((CategoryTheory.Category.comp_id x).trans
          (hom_eq (yoneda.obj T) e.hom.snd).symm)
    let k : yoneda.obj T ⟶ Wc.isomSpace := equalizer.lift k0 hk_src
    have hkι : k ≫ equalizer.ι Wc.toSource Wc.toBase = k0 := equalizer.lift_ι _ _
    have hk_id : k ≫ Wc.isomToBase = 𝟙 (yoneda.obj T) := by
      ext s x
      calc ((k ≫ Wc.isomToBase).app s) x = Wc.toBase.app s (k0.app s x) := by
            show Wc.toBase.app s ((k ≫ equalizer.ι Wc.toSource Wc.toBase).app s x) = _
            rw [hkι]
        _ = x := by
            rw [SpaceRep.toBase_app]
            obtain ⟨e⟩ := hobjOfk0 x
            show pt (yoneda.obj T) ((Wc.objOf (k0.app s x)).snd) = x
            exact (hom_eq (yoneda.obj T) e.hom.snd).trans (CategoryTheory.Category.comp_id x)
    have hkey : ∀ {s : Scheme.{u}ᵒᵖ} (y : Wc.isomSpace.obj s),
        k0.app s (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)) =
          (equalizer.ι Wc.toSource Wc.toBase).app s y := by
      intro s y
      have hcond : Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y) =
          Wc.toBase.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y) :=
        congrArg (fun η => η.app s y) (equalizer.condition Wc.toSource Wc.toBase)
      obtain ⟨e1⟩ := hobjOfk0 (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y))
      have e2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c c
            (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)).op).obj c0 ≅
          Wc.objOf ((equalizer.ι Wc.toSource Wc.toBase).app s y) := by
        refine CategoricalPullback.mkIso (eqToIso ?_) (eqToIso ?_) ?_
        · apply ULift.ext
          apply congrArg Discrete.mk
          exact CategoryTheory.Category.comp_id
            (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y))
        · apply ULift.ext
          apply congrArg Discrete.mk
          exact (CategoryTheory.Category.comp_id
            (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y))).trans hcond
        · exact @Subsingleton.elim _ ⟨fun p q => by
            cases p
            cases q
            rfl⟩ _ _
      calc k0.app s (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)) =
            Wc.pointOf (Wc.objOf (k0.app s
              (Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)))) :=
            (Wc.pointOf_objOf _).symm
        _ = Wc.pointOf (Wc.objOf ((equalizer.ι Wc.toSource Wc.toBase).app s y)) :=
            (Wc.pointOf_eq_iff).2 ⟨e1 ≪≫ e2⟩
        _ = (equalizer.ι Wc.toSource Wc.toBase).app s y := Wc.pointOf_objOf _
    have hiso_id : Wc.isomToBase ≫ k = 𝟙 Wc.isomSpace := by
      apply equalizer.hom_ext
      ext s y
      have hcond : Wc.toSource.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y) =
          Wc.toBase.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y) :=
        congrArg (fun η => η.app s y) (equalizer.condition Wc.toSource Wc.toBase)
      calc ((Wc.isomToBase ≫ k) ≫ equalizer.ι Wc.toSource Wc.toBase).app s y =
            k0.app s (Wc.toBase.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)) := by
            show (k ≫ equalizer.ι Wc.toSource Wc.toBase).app s
              (Wc.toBase.app s ((equalizer.ι Wc.toSource Wc.toBase).app s y)) = _
            rw [hkι]
        _ = (equalizer.ι Wc.toSource Wc.toBase).app s y := by
            rw [← hcond]
            exact hkey y
        _ = ((𝟙 Wc.isomSpace) ≫ equalizer.ι Wc.toSource Wc.toBase).app s y := rfl
    exact ⟨k, hiso_id, hk_id⟩
  letI : CategoryTheory.Category.{u + 1, u + 1}
      (Pseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor
        (schemeStack B).toSchPseudofunctor) :=
    CategoryTheory.Pseudofunctor.StrongTrans.homCategory
  obtain ⟨e, he⟩ := exists_isomSpace_iso_of_iso (Iso.refl c) (eqToIso hc) Wc W
  haveI : IsIso Wc.isomToBase := hWc
  haveI : IsIso (e.hom ≫ W.isomToBase) := by
    rw [he]
    exact hWc
  exact IsIso.of_isIso_comp_left e.hom W.isomToBase

/-- A separated stack over a base has a proper coherent relative diagonal over the base. -/
private theorem properStack_diagonal_of_separated {B : Scheme.{u}} (𝒴 : StackOver B)
    (h𝒴 : dmFiniteTypeProperStacks.IsSeparatedStack 𝒴) :
    ∃ (δ : 𝒴.X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} 𝒴.toBase 𝒴.toBase)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒴.toBase 𝒴.toBase ≅
        𝟙 𝒴.X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒴.toBase 𝒴.toBase ≅
        𝟙 𝒴.X.toSchPseudofunctor),
      eA.hom ▷ 𝒴.toBase =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒴.toBase 𝒴.toBase) 𝒴.toBase).hom ≫
          δ ◁ (twoFibreProductComm 𝒴.toBase 𝒴.toBase).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒴.toBase 𝒴.toBase) 𝒴.toBase).inv ≫
              eB.hom ▷ 𝒴.toBase ∧
        IsProperStack δ := by
  obtain ⟨δ, eA, eB, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} 𝒴.toBase 𝒴.toBase 𝒴.X.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _)
  have hcompat' : eA.hom ▷ 𝒴.toBase =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒴.toBase 𝒴.toBase) 𝒴.toBase).hom ≫
        δ ◁ (twoFibreProductComm 𝒴.toBase 𝒴.toBase).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒴.toBase 𝒴.toBase) 𝒴.toBase).inv ≫
            eB.hom ▷ 𝒴.toBase :=
    (Category.comp_id _).symm.trans hcompat
  refine ⟨δ, eA, eB, hcompat', ?_⟩
  haveI : IsSeparated (Over.mk (𝟙 B)).hom := by
    show IsSeparated (𝟙 B)
    infer_instance
  haveI : LocallyOfFiniteType (Over.mk (𝟙 B)).hom := by
    show LocallyOfFiniteType (𝟙 B)
    infer_instance
  haveI : QuasiCompact (Over.mk (𝟙 B)).hom := by
    show QuasiCompact (𝟙 B)
    infer_instance
  have h𝒴Bsep : dmFiniteTypeProperStacks.IsSeparatedStack
      ⟨schemeStack B, schemeStackMap (𝟙 B)⟩ :=
    (schemeStackOver_dm_ft (Over.mk (𝟙 B))).2.1
  refine ⟨fun T => 𝒴.X.isGroupoid T, fun T =>
    twoFibreProduct_isGroupoid.{u, u + 1} 𝒴.toBase 𝒴.toBase
      (fun T => 𝒴.X.isGroupoid T) (fun T => 𝒴.X.isGroupoid T) T, fun T t => ?_⟩
  obtain ⟨R, S, i, hS, hiclose, hi⟩ :=
    relativeDiagonalTest_closedIn_sourceIsom h𝒴.1 h𝒴Bsep
      (Over.homMk 𝒴.toBase (by
        simp only [StackOver.toOver_hom]
        apply strongTrans_eq_of_pt
        intro S x
        have hobj : (((𝒴.toBase ≫ schemeStackMap (𝟙 B)) :
            𝒴.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor).app
            (.mk (op S))).toFunctor.obj x =
          ((schemeStackMap (𝟙 B)).app (.mk (op S))).toFunctor.obj
            ((𝒴.toBase.app (.mk (op S))).toFunctor.obj x) := rfl
        exact (congrArg (pt (yoneda.obj B)) hobj).trans (by
          obtain ⟨⟨f⟩⟩ := (𝒴.toBase.app (.mk (op S))).toFunctor.obj x
          exact Category.comp_id f))) δ eA eB hcompat' T t
  let c := (t.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have hbase : 𝒴.str c.fst = 𝒴.str c.snd :=
    hom_eq (yoneda.obj B) c.iso.hom
  have hSproper : IsProperHom S.isomToBase := h𝒴.2 T _ _ hbase S
  refine ⟨R, ?_⟩
  exact Eq.mpr (congrArg (fun q : R.space ⟶ yoneda.obj T => IsProperHom q) hi).symm
    (isProperHom_comp_closedImmersion i S.isomToBase R.isAlgebraicSpace hS hiclose hSproper)

/-- A representable finite morphism has a proper coherent relative diagonal. -/
private theorem properStack_relative_finite {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (ν : StackOver.Hom 𝒳 𝒴)
    (hν : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left) :
    ∃ (δ : 𝒳.X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left ν.left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left ν.left ≅
        𝟙 𝒳.X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left ν.left ≅
        𝟙 𝒳.X.toSchPseudofunctor),
      eA.hom ▷ ν.left =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left ν.left) ν.left).hom ≫
          δ ◁ (twoFibreProductComm ν.left ν.left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left ν.left) ν.left).inv ≫
              eB.hom ▷ ν.left ∧
        IsProperStack δ := by
  obtain ⟨δ, eA, eB, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} ν.left ν.left 𝒳.X.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _)
  have hcompat' : eA.hom ▷ ν.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left ν.left) ν.left).hom ≫
        δ ◁ (twoFibreProductComm ν.left ν.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left ν.left) ν.left).inv ≫
            eB.hom ▷ ν.left :=
    (Category.comp_id _).symm.trans hcompat
  refine ⟨δ, eA, eB, hcompat', ?_⟩
  have hpE : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      ν.left := by
    refine ⟨hν.1, hν.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hν.2.2 T t
    obtain ⟨Z, T', f', hf', ⟨eArr⟩⟩ := hR
    refine ⟨R, Z, asIso eArr.hom.left, ?_⟩
    have hpre : yoneda.preimage (eArr.hom.left ≫ R.toBase) =
        f' ≫ yoneda.preimage eArr.hom.right := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage]
      exact eArr.hom.w
    have hgUiso : IsIso (yoneda.preimage eArr.hom.right) := by
      refine ⟨yoneda.preimage eArr.inv.right, ?_, ?_⟩
      · apply yoneda.map_injective
        simp only [yoneda.map_preimage, Functor.map_comp]
        have h := congrArg
          (fun φ : Arrow.mk (yoneda.map f') ⟶ Arrow.mk (yoneda.map f') => φ.right)
          eArr.hom_inv_id
        simpa using h
      · apply yoneda.map_injective
        simp only [yoneda.map_preimage, Functor.map_comp]
        have h := congrArg (fun φ : Arrow.mk R.toBase ⟶ Arrow.mk R.toBase => φ.right)
          eArr.inv_hom_id
        simpa using h
    haveI : IsFinite f' := hf'
    haveI : IsFinite (yoneda.preimage eArr.hom.right) := inferInstance
    rw [show (asIso eArr.hom.left).hom = eArr.hom.left from rfl, hpre]
    infer_instance
  have hrep : IsRepresentableWith (fun _ _ _ => True) δ :=
    coherentRelativeDiagonal_isRepresentableWith ν hpE δ eA eB hcompat'
  refine ⟨hrep.1, hrep.2.1, fun T t => ?_⟩
  obtain ⟨R, -⟩ := hrep.2.2 T t
  refine ⟨R, ?_⟩
  obtain ⟨U, φ, hφ, g, e, ⟨eT⟩⟩ :=
    coherentRelativeDiagonal_baseChange_finiteDiagonal ν hν δ eA eB hcompat' T t
  haveI : IsFinite φ := hφ
  haveI : IsSeparated φ := inferInstance
  exact forall_isProperHom_toBase_of_equivalence
    (f := δ)
    (f' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (CategoryTheory.Limits.pullback.diagonal φ)))
    (t := t) (t' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))
    (e := Bicategory.Equivalence.symm e)
    (eT := Bicategory.whiskerLeftIso e.inv eT.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.counit _ ≪≫ λ_ _)
    (fun R' => separatedSchemeDiagonal_isProperHom_toBase φ
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) R') R

/-- Separatedness over the base transfers along a representable finite morphism to a separated
stack: the relative diagonal of the source over the base factors through the proper relative
diagonal of the finite morphism and the base change of the target diagonal. -/
private theorem separated_of_finiteRep {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (h𝒴 : dmFiniteTypeProperStacks.IsSeparatedStack 𝒴)
    (h𝒳alg : IsAlgebraicStack 𝒳.X) (ν : StackOver.Hom 𝒳 𝒴)
    (hν : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 := by
  obtain ⟨δν, eAν, eBν, hcompatν, hpropν⟩ := properStack_relative_finite ν hν
  obtain ⟨δ𝒴, eA𝒴, eB𝒴, hcompat𝒴, hprop𝒴⟩ := properStack_diagonal_of_separated 𝒴 h𝒴
  obtain ⟨δx, eAx, eBx, hcompatx, hpropx⟩ :=
    dmStackProperComposition_sep ν.left 𝒴.toBase ⟨δν, eAν, eBν, hcompatν, hpropν⟩
      ⟨δ𝒴, eA𝒴, eB𝒴, hcompat𝒴, hprop𝒴⟩
  have hw : ν.left.vcomp 𝒴.toBase = 𝒳.toBase := by
    have h : ν.left ≫ 𝒴.toBase = 𝒳.toBase := by
      have h0 : ν.left ≫ (StackOver.toOver 𝒴).hom = (StackOver.toOver 𝒳).hom := Over.w ν
      rwa [StackOver.toOver_hom, StackOver.toOver_hom] at h0
    exact h
  revert hcompatx eBx eAx hpropx δx
  generalize hv : ν.left.vcomp 𝒴.toBase = q'
  have hwq : q' = 𝒳.toBase := hv.symm.trans hw
  subst hwq
  intro δx eAx eBx hcompatx hpropx
  refine ⟨h𝒳alg, fun T a b hsame R₀ => ?_⟩
  -- The pair map to `𝒳 ×_B 𝒳` from the equal structure maps.
  have hθ : a.vcomp 𝒳.toBase = b.vcomp 𝒳.toBase := by
    apply strongTrans_eq_of_pt
    intro S x
    obtain ⟨⟨f⟩⟩ := x
    have ha : 𝒳.str ((a.app (.mk (op S))).toFunctor.obj ⟨⟨f⟩⟩) =
        f ≫ 𝒳.str ((a.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
      have h1 := str_obj_comp 𝒳 f a
      rw [show ((a.app (.mk (op S))).toFunctor.obj ⟨⟨f⟩⟩) =
          (a.app (.mk (op S))).toFunctor.obj
            (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) from rfl]
      exact h1
    have hb : 𝒳.str ((b.app (.mk (op S))).toFunctor.obj ⟨⟨f⟩⟩) =
        f ≫ 𝒳.str ((b.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
      have h1 := str_obj_comp 𝒳 f b
      rw [show ((b.app (.mk (op S))).toFunctor.obj ⟨⟨f⟩⟩) =
          (b.app (.mk (op S))).toFunctor.obj
            (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) from rfl]
      exact h1
    exact ha.trans (congrArg (f ≫ ·) hsame |>.trans hb.symm)
  let tB : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} 𝒳.toBase 𝒳.toBase :=
    TauCeti.Stack.twoFiberProduct.lift 𝒳.toBase 𝒳.toBase a b (eqToIso hθ)
  let αa : tB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒳.toBase 𝒳.toBase ≅ a :=
    TauCeti.Stack.twoFiberProduct.liftCompFst 𝒳.toBase 𝒳.toBase a b (eqToIso hθ)
  let αb : tB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒳.toBase 𝒳.toBase ≅ b :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd 𝒳.toBase 𝒳.toBase a b (eqToIso hθ)
  obtain ⟨Rtest, Srep, U, m, s, i, _hSisk, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback h𝒳alg
      (schemeStack_isDeligneMumford B).isAlgebraicStack 𝒳.toBase δx eAx eBx hcompatx T tB
  have hceq : (tB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒳.toBase 𝒳.toBase).vcomp
        𝒳.toBase =
      (tB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒳.toBase 𝒳.toBase).vcomp
        𝒳.toBase := by
    apply strongTrans_eq_of_pt
    intro S x
    exact hom_eq (yoneda.obj B)
      (((tB.app (.mk (op S))).toFunctor.obj x).iso.hom)
  haveI : IsIso U.isomToBase := isIso_isomToBase_of_eq hceq U
  haveI : IsIso s := by
    have key : U.isomToBase ≫ s = 𝟙 _ := by
      have h2 : (U.isomToBase ≫ s) ≫ U.isomToBase = U.isomToBase := by
        rw [Category.assoc, hs, Category.comp_id]
      exact (cancel_mono U.isomToBase).mp (by rw [Category.id_comp]; exact h2)
    exact ⟨U.isomToBase, hs, key⟩
  have hi_iso : IsIso i := hpb.isIso_fst_of_isIso
  have hi_eq : i ≫ Srep.isomToBase = Rtest.toBase :=
    (congrArg (i ≫ ·) hm.symm).trans
      ((Category.assoc i m U.isomToBase).symm.trans
        ((congrArg (· ≫ U.isomToBase) hpb.w).trans
          ((Category.assoc Rtest.toBase s U.isomToBase).trans
            ((congrArg (Rtest.toBase ≫ ·) hs).trans (Category.comp_id _)))))
  have hpropx' : IsRepresentableWith IsProperHom δx := hpropx
  have hRtest : IsProperHom Rtest.toBase := by
    obtain ⟨R₁, hR₁⟩ := hpropx'.2.2 T tB
    exact isProperHom_toBase_of_spaceRep_eq R₁ Rtest hR₁
  have hSrep : IsProperHom Srep.isomToBase :=
    (isProperHom_iff_of_iso (asIso i) hi_eq).mp hRtest
  obtain ⟨e, he⟩ := exists_isomSpace_iso_of_iso αa.symm αb.symm R₀ Srep
  exact (isProperHom_iff_of_iso e he).mpr hSrep

/-- Finite representability over an integral closed substack preserves the separated finite-type
Deligne–Mumford conditions on the source. -/
@[blueprint "normalization_source_descent_source_properties"]
theorem normalization_source_descent_source_properties (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (S : StackOver (Spec (CommRingCat.of K)))
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (_hνFin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left) :
    IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S := by
  let 𝒲 : StackOver (Spec (CommRingCat.of K)) := W.W.toStackOver X
  have h𝒲DM : IsDeligneMumford 𝒲.X := closedSubstack_is_delignemumford X W
  have h𝒲Sep : dmFiniteTypeProperStacks.IsSeparatedStack 𝒲 :=
    closedSubstack_is_separated X W
  have h𝒲FT : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒲 :=
    closedSubstack_is_finite_type X W
  -- Pull back the étale atlas of `𝒲` to get an étale atlas of `S`.
  obtain ⟨U, p𝒲, hp𝒲Et, hp𝒲Surj⟩ := W.etaleAtlas_exists
  obtain ⟨Z, _f, p', _hf, hp', _hstr'⟩ :=
    exists_pullback_atlas ν _hνFin p𝒲
  -- Pull back a finite-type smooth atlas of `𝒲` to get one of `S`.
  obtain ⟨_hAlg𝒲, A𝒲, hqcA, hlftA⟩ := h𝒲FT
  obtain ⟨Z₂, f₂, p₂', hf₂, hp₂', hstr₂⟩ :=
    exists_pullback_atlas ν _hνFin A𝒲.map
  let Aₛ : SmoothAtlas S.X.toSchPseudofunctor :=
    ⟨Z₂, p₂', hp₂' A𝒲.isSmooth, hp₂' A𝒲.isSurjective⟩
  -- `S` is algebraic: representability of maps into `S` by postcomposition with `ν`.
  have hAlgS : IsAlgebraicStack S.X := by
    refine ⟨fun U a => ?_, ⟨Aₛ⟩⟩
    refine ⟨(schemeStack U).isGroupoid, S.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨Srep, _⟩ := _hνFin.2.2 T (t.vcomp ν.left)
    obtain ⟨Rrep, _⟩ :=
      (h𝒲DM.isAlgebraicStack.diagonal U (a.vcomp ν.left)).2.2 T (t.vcomp ν.left)
    obtain ⟨R'⟩ := spaceRep_of_postcomp a ν.left t Srep Rrep
    exact ⟨R', trivial⟩
  have hDM : IsDeligneMumford S.X :=
    ⟨hAlgS, Z, p', hp' hp𝒲Et, hp' hp𝒲Surj⟩
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack S :=
    separated_of_finiteRep h𝒲Sep hAlgS ν _hνFin
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack S := by
    refine ⟨hAlgS, Aₛ, ?_, ?_⟩
    · haveI : IsFinite f₂ := hf₂
      haveI : QuasiCompact (𝒲.str ((A𝒲.map.app (.mk (op A𝒲.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A𝒲.U ⟶ A𝒲.U)) from ⟨⟨𝟙 A𝒲.U⟩⟩))) := hqcA
      rw [show S.atlasStr Aₛ =
          S.str ((p₂'.app (.mk (op Z₂))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Z₂ ⟶ Z₂)) from ⟨⟨𝟙 Z₂⟩⟩)) from rfl, hstr₂]
      infer_instance
    · haveI : IsFinite f₂ := hf₂
      haveI : LocallyOfFiniteType (𝒲.str ((A𝒲.map.app (.mk (op A𝒲.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A𝒲.U ⟶ A𝒲.U)) from ⟨⟨𝟙 A𝒲.U⟩⟩))) := hlftA
      rw [show S.atlasStr Aₛ =
          S.str ((p₂'.app (.mk (op Z₂))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Z₂ ⟶ Z₂)) from ⟨⟨𝟙 Z₂⟩⟩)) from rfl, hstr₂]
      infer_instance
  exact ⟨hDM, hSep, hFT⟩

end HodgeAtoms.Stack.IntegralSubstack

