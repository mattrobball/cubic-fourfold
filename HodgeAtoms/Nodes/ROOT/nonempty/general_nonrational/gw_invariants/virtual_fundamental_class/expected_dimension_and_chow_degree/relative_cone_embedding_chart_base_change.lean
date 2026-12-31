module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.NatIso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- Evaluation of `schemeStackMap φ` on a `schemePt`. -/
theorem schemeStackMap_obj_schemePt {V' V : Scheme.{u}} (φ : V' ⟶ V)
    (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ V') :
    ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj (schemePt k) =
      schemePt (k ≫ φ) := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).injective
  rw [objEquiv_schemePt, HodgeAtoms.schemeStackMap_def]
  exact congrArg (· ≫ φ) (objEquiv_schemePt k)

/-- Evaluation of `ofPresheafHom (yoneda.map φ)` on a `schemePt`. -/
theorem ofPresheafHom_yoneda_obj_schemePt {V' V : Scheme.{u}} (φ : V' ⟶ V)
    (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ V') :
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).app ⟨b⟩).toFunctor.obj (schemePt k) =
      schemePt (k ≫ φ) := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).injective
  rw [objEquiv_schemePt]
  exact congrArg (· ≫ φ) (objEquiv_schemePt k)

/-- Every object in the fibre of a scheme stack is `schemePt` of its `objEquiv`. -/
theorem eq_schemePt_objEquiv {V : Scheme.{u}} (b : Scheme.{u}ᵒᵖ)
    (x : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩) :
    x = schemePt (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b x) := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).injective
  exact (objEquiv_schemePt _).symm

/-- Transport of `(α.hom.as.app ⟨b⟩).toNatTrans.app x` along an equality `x = y`. -/
theorem strongTrans_iso_hom_app_of_eq {F G : SchPseudofunctor.{u}} {f g : F ⟶ G}
    (α : f ≅ g) {b : Scheme.{u}ᵒᵖ} {x y : F.obj ⟨b⟩} (h : x = y) :
    (α.hom.as.app ⟨b⟩).toNatTrans.app x =
      (f.app ⟨b⟩).toFunctor.map (eqToHom h) ≫
      (α.hom.as.app ⟨b⟩).toNatTrans.app y ≫
      (g.app ⟨b⟩).toFunctor.map (eqToHom h.symm) := by
  subst h
  simp

/-- Any two morphisms in a fibre of a scheme stack are equal. -/
theorem schemeFibre_hom_ext {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (m₁ m₂ : x ⟶ y) : m₁ = m₂ :=
  Subsingleton.elim (α := x.down ⟶ y.down) m₁ m₂

/-- Transport of `((φ.app ⟨b⟩).toFunctor.obj x).iso.hom` along an equality `x = y`. -/
theorem twoFiberProduct_obj_iso_hom_of_eq {X Y Z K : SchPseudofunctor.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z}
    (φ : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
    {b : Scheme.{u}ᵒᵖ} {x y : K.obj ⟨b⟩} (h : x = y) :
    ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom =
      (f.app ⟨b⟩).toFunctor.map (((φ.app ⟨b⟩).toFunctor.map (eqToHom h)).fst) ≫
      ((φ.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
      (g.app ⟨b⟩).toFunctor.map (((φ.app ⟨b⟩).toFunctor.map (eqToHom h.symm)).snd) := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  change ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom =
    (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
    ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
    (g.app ⟨b⟩).toFunctor.map (𝟙 _)
  simp

/-- Transport of `(R.objOf x).iso.hom` along an equality `x = y` in `R.space.obj b`. -/
theorem SpaceRep.objOf_iso_hom_of_eq {F G : SchPseudofunctor.{u}} {f : F ⟶ G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) {b : Scheme.{u}ᵒᵖ} {x y : R.space.obj b} (h : x = y) :
    (R.objOf x).iso.hom =
      (f.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => (R.objOf z).fst) h)) ≫
      (R.objOf y).iso.hom ≫
      (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => (R.objOf z).snd) h.symm)) := by
  subst h
  simp

/-- A morphism of scheme presheaves that is relatively representable and surjective induces a
surjective map on points. -/
theorem presheaf_surjective_points_surjective {F G : SchemePresheaf.{u}}
    (f : F ⟶ G) (hf : MorphismProperty.presheaf @Surjective f) :
    Function.Surjective (Points.map f) := by
  intro p
  obtain ⟨ξ, rfl⟩ := Points.exists_rep p
  let g : yoneda.obj ξ.S ⟶ G := yonedaEquiv.symm ξ.x
  let W : Scheme.{u} := hf.rep.pullback g
  let π₁ : yoneda.obj W ⟶ F := hf.rep.fst g
  let π₂ : W ⟶ ξ.S := hf.rep.snd g
  have hpb : IsPullback π₁ (yoneda.map π₂) f g := hf.rep.isPullback g
  have hsurj : Surjective π₂ := hf.property_snd g
  obtain ⟨K₀, hK₀, ⟨e₀⟩⟩ := ξ.isSpecOfField
  have hne : Nonempty ξ.S := by
    have : Field ↥K₀ := hK₀.toField
    obtain ⟨s₀⟩ : Nonempty (Spec K₀) := inferInstance
    exact ⟨e₀.inv s₀⟩
  obtain ⟨s⟩ := hne
  obtain ⟨w, _⟩ := hsurj.surj s
  let K : Scheme.{u} := Spec (W.residueField w)
  have hK : IsSpecOfField K := IsSpecOfField.ofSpec _ (Field.toIsField _)
  refine ⟨Points.mk ⟨K, hK, π₁.app (op K) (W.fromSpecResidueField w)⟩, ?_⟩
  rw [Points.map_mk]
  apply Points.sound
  refine ⟨K, hK, 𝟙 K, W.fromSpecResidueField w ≫ π₂, ?_⟩
  have h1 : G.map (𝟙 K).op (f.app (op K) (π₁.app (op K) (W.fromSpecResidueField w))) =
      yonedaEquiv (yoneda.map (W.fromSpecResidueField w) ≫ π₁ ≫ f) := by
    rw [op_id, CategoryTheory.Functor.map_id, types_id_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rfl
  have hgx : yonedaEquiv g = ξ.x := Equiv.apply_symm_apply yonedaEquiv ξ.x
  have h2 : G.map (W.fromSpecResidueField w ≫ π₂).op ξ.x =
      yonedaEquiv (yoneda.map (W.fromSpecResidueField w ≫ π₂) ≫ g) := by
    rw [← hgx, yonedaEquiv_naturality]
  rw [h1, h2]
  exact congrArg yonedaEquiv (by rw [Functor.map_comp_assoc, ← hpb.w])

/-- Precomposing a morphism `q : G ⟶ h_T` satisfying `HoldsViaSome @Etale` with a relatively
representable étale surjective morphism `f : F ⟶ G` still satisfies `HoldsViaSome @Etale`. -/
theorem holdsViaSome_etale_comp_of_presheaf_etale_surjective
    {F G : SchemePresheaf.{u}} {T : Scheme.{u}}
    (f : F ⟶ G)
    (hfEt : MorphismProperty.presheaf @Etale f)
    (hfSurj : MorphismProperty.presheaf @Surjective f)
    (q : G ⟶ yoneda.obj T)
    (hq : HoldsViaSome @Etale q) :
    HoldsViaSome @Etale (f ≫ q) := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q).mp hq
  let W : Scheme.{u} := hfEt.rep.pullback π.a
  let fstW : yoneda.obj W ⟶ F := hfEt.rep.fst π.a
  let sndW : W ⟶ π.U := hfEt.rep.snd π.a
  have hpb : IsPullback fstW (yoneda.map sndW) f π.a := hfEt.rep.isPullback π.a
  have hEtSnd : Etale sndW := hfEt.property_snd π.a
  have hEtFst : MorphismProperty.presheaf @Etale fstW :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale).of_isPullback
      hpb.flip π.isEtaleAtlas.etale
  have hSurjFst : MorphismProperty.presheaf @Surjective fstW :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective).of_isPullback
      hpb.flip π.isEtaleAtlas.surjective
  have _ := hfSurj
  refine (holdsViaSome_iff_exists (f ≫ q)).mpr ⟨⟨W, fstW, ⟨hEtFst, hSurjFst⟩⟩, ?_⟩
  have hcomp : yoneda.preimage (fstW ≫ f ≫ q) = sndW ≫ yoneda.preimage (π.a ≫ q) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hpb.w,
      Category.assoc]
  rw [hcomp]
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact MorphismProperty.comp_mem @Etale _ _ hEtSnd hπ

end HodgeAtoms.Stack
