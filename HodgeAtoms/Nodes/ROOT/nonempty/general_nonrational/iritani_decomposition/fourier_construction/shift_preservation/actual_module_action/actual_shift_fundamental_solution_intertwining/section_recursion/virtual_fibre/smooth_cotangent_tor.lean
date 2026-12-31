module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Representable
import StacksFrontier.AlgebraicGeometry.Spaces.Category
import StacksFrontier.AlgebraicGeometry.Spaces.FibreProduct
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceSchemeComparison
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import StacksFrontier.CategoryTheory.Limits.BinaryProductDiagonal
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectFibres
public import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

universe u

/-- A smooth morphism of schemes induces a morphism of scheme stacks representable by
algebraic spaces whose projections are smooth. -/
theorem schemeStackMap_representableSmooth {Y X : Scheme.{u}} (r : Y ⟶ X) [Smooth r] :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) (schemeStackMap r) := by
  have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
    fun W T => isGroupoid (yoneda.obj W) T
  refine ⟨hgpd Y, hgpd X, fun T t => ?_⟩
  let g : T ⟶ X := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap r) = yoneda.map r := by
    ext b x
    rfl
  have hp : IsPullback (yoneda.map (Limits.pullback.fst r g))
      (yoneda.map (Limits.pullback.snd r g))
      (homOfStrongTrans (schemeStackMap r)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback r g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj X)
    (m := schemeStackMap r) (t := t)
    (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj (Limits.pullback r g)) hp
  let e : yoneda.obj (Limits.pullback r g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback r g, e.hom, (TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd r g) := by
    rw [htoBase]
    simp [π, e]
  change Smooth (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  infer_instance

/-- A morphism `a : F ⟶ G` between algebraic spaces with `MorphismProperty.presheaf P a`
induces a stack morphism satisfying `IsRepresentableWith (HoldsViaSome P)`. -/
theorem isRepresentableWith_of_presheaf
    {F G : AlgSpace.{u}} (a : F.obj ⟶ G.obj)
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (ha : P.presheaf a) :
    IsRepresentableWith (HoldsViaSome P) (ofPresheafHom a) := by
  refine ⟨(ofAlgSpace F).isGroupoid, (ofAlgSpace G).isGroupoid, ?_⟩
  intro T t
  let t' : yoneda.obj T ⟶ G.obj := homOfStrongTrans t
  obtain ⟨W, p₂, p₁, hpb⟩ := ha.rep t'
  have hP : P p₂ := ha.property t' p₁ p₂ hpb
  have hW : Spaces.IsAlgebraicSpace (yoneda.obj W) := (AlgSpace.ofScheme.obj W).property
  obtain ⟨R, eR, htoBase⟩ := exists_spaceRep_toBase_eq (X := F) (Y := G) (m := ofPresheafHom a)
    (t := t) hW hpb
  refine ⟨R, ?_⟩
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
  let idPres : EtalePresentation (yoneda.obj W) :=
    ⟨W, 𝟙 (yoneda.obj W),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj W),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj W)⟩⟩
  have h1 : HoldsViaSome P (yoneda.map p₂) := ⟨idPres, by simpa [idPres] using hP⟩
  have h2 : HoldsViaSome P (eqToHom eR ≫ yoneda.map p₂) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso eR) (yoneda.map p₂)).2 h1
  rwa [← htoBase] at h2


/-- Two `SpaceRep`s of the same cospan have isomorphic spaces over the base scheme. -/
theorem spaceRep_iso_over_base
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R₁ R₂ : SpaceRep f t) :
    ∃ e : R₁.space ≅ R₂.space, e.hom ≫ R₂.toBase = R₁.toBase := by
  let hom : R₁.space ⟶ R₂.space :=
    { app := fun b => TypeCat.ofHom fun x => R₂.pointOf (R₁.objOf x)
      naturality := fun b b' u => by
        ext x
        show R₂.pointOf (R₁.objOf (R₁.space.map u x)) = R₂.space.map u (R₂.pointOf (R₁.objOf x))
        rw [← R₂.pointOf_restrict]
        exact R₂.pointOf_eq_iff.2 ⟨(R₁.naturality u).app ⟨⟨x⟩⟩⟩ }
  let inv : R₂.space ⟶ R₁.space :=
    { app := fun b => TypeCat.ofHom fun x => R₁.pointOf (R₂.objOf x)
      naturality := fun b b' u => by
        ext x
        show R₁.pointOf (R₂.objOf (R₂.space.map u x)) = R₁.space.map u (R₁.pointOf (R₂.objOf x))
        rw [← R₁.pointOf_restrict]
        exact R₁.pointOf_eq_iff.2 ⟨(R₂.naturality u).app ⟨⟨x⟩⟩⟩ }
  refine ⟨⟨hom, inv, ?_, ?_⟩, ?_⟩
  · ext b x
    show R₁.pointOf (R₂.objOf (R₂.pointOf (R₁.objOf x))) = x
    have he : Nonempty (R₂.objOf (R₂.pointOf (R₁.objOf x)) ≅ R₁.objOf x) :=
      R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf _)
    exact (R₁.pointOf_eq_iff.2 he).trans (R₁.pointOf_objOf x)
  · ext b x
    show R₂.pointOf (R₁.objOf (R₁.pointOf (R₂.objOf x))) = x
    have he : Nonempty (R₁.objOf (R₁.pointOf (R₂.objOf x)) ≅ R₂.objOf x) :=
      R₁.pointOf_eq_iff.1 (R₁.pointOf_objOf _)
    exact (R₂.pointOf_eq_iff.2 he).trans (R₂.pointOf_objOf x)
  · ext b x
    show R₂.toBase.app b (R₂.pointOf (R₁.objOf x)) = R₁.toBase.app b x
    rw [R₂.toBase_pointOf, R₁.objOf_snd, objEquiv_schemePt]


/-- If `schemeStackMap g` is representable with `HoldsViaSome @Smooth`, then `Smooth g`. -/
theorem smooth_of_isRepresentableWith_schemeStackMap
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap g)) :
    Smooth g := by
  obtain ⟨R, hR⟩ := hg.2.2 Y (𝟙 (schemeStack Y).toSchPseudofunctor)
  have hpb : IsPullback (𝟙 (yoneda.obj X)) (yoneda.map g) (yoneda.map g) (𝟙 (yoneda.obj Y)) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨R₀, eR₀, htoBase₀⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj X) (Y := AlgSpace.ofScheme.obj Y)
    (m := schemeStackMap g) (t := 𝟙 (schemeStack Y).toSchPseudofunctor)
    (AlgSpace.ofScheme.obj X).property hpb
  obtain ⟨eIso, heIso⟩ := spaceRep_iso_over_base R₀ R
  have hR₀ : HoldsViaSome @Smooth R₀.toBase := by
    rw [← heIso]
    exact (holdsViaSome_comp_iso_iff_aux eIso R.toBase).2 hR
  rw [htoBase₀] at hR₀
  have hY : HoldsViaSome @Smooth (yoneda.map g) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso eR₀) (yoneda.map g)).1 hR₀
  have hEv := (holdsViaSome_iff_holdsViaEvery (Or.inl rfl)
    (AlgSpace.ofScheme.obj X).property (yoneda.map g)).1 hY
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
  let idPres : EtalePresentation (yoneda.obj X) :=
    ⟨X, 𝟙 (yoneda.obj X),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj X),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj X)⟩⟩
  have h := hEv idPres
  change Smooth (yoneda.preimage (𝟙 (yoneda.obj X) ≫ yoneda.map g)) at h
  rw [Category.id_comp, Functor.preimage_map] at h
  exact h


/-- For a presheaf `F` on all schemes, a scheme `A` with `hA0 : B.Contains (A ⨯ S₀)`, and a
morphism `a : yoneda.obj A ⟶ F` with `P.presheaf a`, the induced morphism from
`siteObject B S₀ hS₀ hA0 prod.snd` to the restriction `toScheme.op ⋙ F` has
`(P.inverseImage toScheme).presheaf`. -/
theorem presheaf_restrict_of_contains_prod
    {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    {F : SchemePresheaf.{u}} {A : Scheme.{u}} (a : yoneda.obj A ⟶ F)
    (hA0 : B.Contains (A ⨯ S₀))
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (ha : P.presheaf a) :
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀
    let A₀ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
      Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hA0 (prod.snd : A ⨯ S₀ ⟶ S₀)
    let aRes : yoneda.obj A₀ ⟶ ι.op ⋙ F :=
      yonedaEquiv.symm (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a))
    (P.inverseImage ι).presheaf aRes := by
  intro ι A₀ aRes
  refine MorphismProperty.relative.of_exists fun T g => ?_
  let gsec : F.obj (op (ι.obj T)) := yonedaEquiv (F := ι.op ⋙ F) g
  let g' : yoneda.obj (ι.obj T) ⟶ F := yonedaEquiv.symm gsec
  obtain ⟨W, p₂, p₁, hpb⟩ := ha.rep g'
  have hP : P p₂ := ha.property g' p₁ p₂ hpb
  let p₁' : W ⟶ A := yoneda.preimage p₁
  have hp₁' : yoneda.map p₁' = p₁ := Functor.map_preimage yoneda p₁
  rw [← hp₁'] at hpb
  have hw_F : F.map p₁'.op (yonedaEquiv a) = F.map p₂.op gsec := by
    have := hpb.w
    rw [show a = yonedaEquiv.symm (yonedaEquiv a) from (Equiv.symm_apply_apply _ _).symm,
      yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at this
    exact yonedaEquiv.symm.injective this
  let qA : W ⟶ A ⨯ S₀ := prod.lift p₁' (p₂ ≫ B.inclusion.map T.hom)
  have hqA_S : qA ≫ prod.snd = p₂ ≫ B.inclusion.map T.hom := prod.lift_snd _ _
  have hW : B.Contains W := by
    let m : W ⟶ pullback (prod.snd : A ⨯ S₀ ⟶ S₀) (B.inclusion.map T.hom) :=
      pullback.lift qA p₂ hqA_S
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ p₁' = k' ≫ p₁' := by
        have := congrArg (· ≫ pullback.fst _ _ ≫ prod.fst) hk
        simpa [m, qA] using this
      have e₂ : k ≫ p₂ = k' ≫ p₂ := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z)))
        (x₁ := k) (y₁ := k') e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hA0 T.left.property)
  let W' : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hW (p₂ ≫ B.inclusion.map T.hom)
  let fst : W' ⟶ A₀ := Over.homMk (ObjectProperty.homMk qA)
    (B.inclusion.map_injective (by rw [Functor.map_comp]; exact hqA_S))
  let snd : W' ⟶ T := Over.homMk (ObjectProperty.homMk p₂)
    (B.inclusion.map_injective (by rw [Functor.map_comp]; rfl))
  have map_comp_app : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj (op Z)),
      F.map (f ≫ g).op x = F.map f.op (F.map g.op x) := fun f g x => by
    rw [op_comp, Functor.map_comp]; rfl
  have hw_res : yoneda.map fst ≫ aRes = yoneda.map snd ≫ g := by
    apply (yonedaEquiv (F := ι.op ⋙ F)).injective
    have hL : yonedaEquiv (F := ι.op ⋙ F) (yoneda.map fst ≫ aRes) =
        F.map qA.op (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a)) := by
      dsimp only [aRes]
      rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    have hR : yonedaEquiv (F := ι.op ⋙ F) (yoneda.map snd ≫ g) = F.map p₂.op gsec := by
      rw [show g = (yonedaEquiv (F := ι.op ⋙ F)).symm gsec from (Equiv.symm_apply_apply _ _).symm,
        yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    rw [hL, hR, ← map_comp_app, prod.lift_fst]
    exact hw_F
  refine ⟨W', yoneda.map fst, snd, ?_, hP⟩
  refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app hw_res fun Y => ?_
  have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app Y) hw_res, ?_, ?_⟩
  · rintro k₁ k₂ ⟨e₁, e₂⟩
    apply ι.map_injective
    refine Types.ext_of_isPullback hY ?_ ?_
    · change ι.map k₁ ≫ p₁' = ι.map k₂ ≫ p₁'
      have := congrArg (fun m => ι.map m ≫ prod.fst) e₁
      simpa [ι, fst, qA] using this
    · change ι.map k₁ ≫ p₂ = ι.map k₂ ≫ p₂
      simpa [ι, snd] using congrArg ι.map e₂
  · intro u₁ u₂ hu
    have hu_F : F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) = F.map (ι.map u₂).op gsec := by
      have hL : aRes.app Y u₁ = F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) := by
        change F.map (ι.map u₁).op (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a)) = _
        rw [← map_comp_app]
      have hR : g.app Y u₂ = F.map (ι.map u₂).op gsec := by
        have := NatTrans.naturality_apply g u₂.op (𝟙 T)
        simpa [gsec, yonedaEquiv] using this
      exact hL.symm.trans (hu.trans hR)
    have hu_F' : a.app (op (ι.obj Y.unop)) (ι.map u₁ ≫ prod.fst) =
        g'.app (op (ι.obj Y.unop)) (ι.map u₂) := by
      have ha_app : a.app (op (ι.obj Y.unop)) (ι.map u₁ ≫ prod.fst) =
          F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) := by
        simpa [yonedaEquiv] using NatTrans.naturality_apply a (ι.map u₁ ≫ prod.fst).op (𝟙 A)
      have hg'_app : g'.app (op (ι.obj Y.unop)) (ι.map u₂) = F.map (ι.map u₂).op gsec := rfl
      rw [ha_app, hg'_app, hu_F]
    obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY (ι.map u₁ ≫ prod.fst) (ι.map u₂) hu_F'
    change k ≫ p₁' = ι.map u₁ ≫ prod.fst at hk₁
    change k ≫ p₂ = ι.map u₂ at hk₂
    let l : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k) (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change k ≫ p₂ ≫ B.inclusion.map T.hom = B.inclusion.map Y.unop.hom
      rw [← Category.assoc, hk₂, ← Over.w u₂]; rfl))
    refine ⟨l, ι.map_injective ?_, ι.map_injective ?_⟩
    · change k ≫ qA = ι.map u₁
      apply prod.hom_ext
      · simpa [qA] using hk₁
      · rw [Category.assoc, hqA_S, ← Category.assoc, hk₂]
        have hw1 : ι.map u₁ ≫ prod.snd = B.inclusion.map Y.unop.hom := by
          have := congrArg B.inclusion.map (Over.w u₁)
          rw [Functor.map_comp] at this
          exact this
        have hw2 : ι.map u₂ ≫ B.inclusion.map T.hom = B.inclusion.map Y.unop.hom := by
          have := congrArg B.inclusion.map (Over.w u₂)
          rw [Functor.map_comp] at this
          exact this
        exact hw2.trans hw1.symm
    · change k ≫ p₂ = ι.map u₂
      exact hk₂


/-- Reduce `Stacks.AlgebraicGeometry.Space.TorIndependent` of the restricted algebraic spaces
to scheme-level `TorIndependent` of `PV' ⨯ S₀ → AV ⨯ S₀ ← PU ⨯ S₀`. -/
theorem space_torIndependent_of_scheme_prod_torIndependent
    {U₀ V₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (q : V'₀ ⟶ V₀)
    {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hU0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj))
    (hV0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj))
    (hV'0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj))
    {AV PU PV' : Scheme.{u}}
    (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
    (hAV0 : B.Contains (AV ⨯ S₀))
    (aPU : yoneda.obj PU ⟶ pullback d.hom aV)
    (haPU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPU)
    (hPU0 : B.Contains (PU ⨯ S₀))
    (aPV' : yoneda.obj PV' ⟶ pullback q.hom aV)
    (haPV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPV')
    (hPV'0 : B.Contains (PV' ⨯ S₀))
    (hScheme : Stacks.AlgebraicGeometry.TorIndependent
      (prod.map (yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)) (𝟙 S₀))
      (prod.map (yoneda.preimage (aPU ≫ pullback.snd d.hom aV)) (𝟙 S₀))) :
    let Um0 : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
    let V0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
    let V'0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
    let dm2 : Um0 ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom)
    let qm2 : V'0m ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom)
    Stacks.AlgebraicGeometry.Space.TorIndependent V'0m.property Um0.property V0m.property
      qm2.hom dm2.hom := by
  intro Um0 V0m V'0m dm2 qm2
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (@Etale.{u})
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (@Etale.{u})
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀
  let W₀ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hAV0 (prod.snd : AV ⨯ S₀ ⟶ S₀)
  let U₀b : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hPV'0 (prod.snd : PV' ⨯ S₀ ⟶ S₀)
  let V₀b : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hPU0 (prod.snd : PU ⨯ S₀ ⟶ S₀)
  let fPV' : PV' ⟶ AV := yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)
  let fPU : PU ⟶ AV := yoneda.preimage (aPU ≫ pullback.snd d.hom aV)
  let uw : U₀b ⟶ W₀ := Over.homMk (ObjectProperty.homMk (prod.map fPV' (𝟙 S₀)))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change prod.map fPV' (𝟙 S₀) ≫ prod.snd = prod.snd; simp))
  let vw : V₀b ⟶ W₀ := Over.homMk (ObjectProperty.homMk (prod.map fPU (𝟙 S₀)))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change prod.map fPU (𝟙 S₀) ≫ prod.snd = prod.snd; simp))
  let c : yoneda.obj W₀ ⟶ V0m.obj :=
    yonedaEquiv.symm (V₀.obj.map (prod.fst : AV ⨯ S₀ ⟶ AV).op (yonedaEquiv aV))
  let a : yoneda.obj U₀b ⟶ V'0m.obj :=
    yonedaEquiv.symm (V'₀.obj.map (prod.fst : PV' ⨯ S₀ ⟶ PV').op
      (yonedaEquiv (aPV' ≫ pullback.fst q.hom aV)))
  let b : yoneda.obj V₀b ⟶ Um0.obj :=
    yonedaEquiv.symm (U₀.obj.map (prod.fst : PU ⨯ S₀ ⟶ PU).op
      (yonedaEquiv (aPU ≫ pullback.fst d.hom aV)))
  let eW : yoneda.obj W₀ ≅ ι.op ⋙ yoneda.obj AV :=
    NatIso.ofComponents
      (fun T =>
        { hom := TypeCat.ofHom fun k => ι.map k ≫ prod.fst
          inv := TypeCat.ofHom fun g => Over.homMk (ObjectProperty.homMk (prod.lift g (B.inclusion.map T.unop.hom)))
            (B.inclusion.map_injective (by rw [Functor.map_comp]; exact prod.lift_snd _ _))
          hom_inv_id := by
            ext k
            apply ι.map_injective
            apply prod.hom_ext
            · change prod.lift (ι.map k ≫ prod.fst) (B.inclusion.map T.unop.hom) ≫ prod.fst = ι.map k ≫ prod.fst
              exact prod.lift_fst _ _
            · change prod.lift (ι.map k ≫ prod.fst) (B.inclusion.map T.unop.hom) ≫ prod.snd = ι.map k ≫ prod.snd
              rw [prod.lift_snd]
              exact (congrArg B.inclusion.map (Over.w k)).symm
          inv_hom_id := by
            ext g
            exact prod.lift_fst _ _ })
      (fun {T₁ T₂} f => by
        ext k
        change ι.map (f.unop ≫ k) ≫ prod.fst = ι.map f.unop ≫ ι.map k ≫ prod.fst
        rw [Functor.map_comp, Category.assoc])
  have hc_eq : eW.hom ≫ ι.op.whiskerLeft aV = c := by
    apply (yonedaEquiv (F := V0m.obj)).injective
    simp only [c, Equiv.apply_symm_apply]
    change aV.app (op (AV ⨯ S₀)) (ι.map (𝟙 W₀) ≫ prod.fst) = _
    have hid : ι.map (𝟙 W₀) = 𝟙 (AV ⨯ S₀) := CategoryTheory.Functor.map_id ι W₀
    rw [hid, Category.id_comp]
    have := NatTrans.naturality_apply aV (prod.fst : AV ⨯ S₀ ⟶ AV).op (𝟙 AV)
    simpa [yonedaEquiv] using this
  have hsqX_raw : IsPullback (ι.op.whiskerLeft (pullback.fst q.hom aV))
      (ι.op.whiskerLeft (pullback.snd q.hom aV) ≫ eW.inv) qm2.hom c := by
    have h1 : IsPullback (ι.op.whiskerLeft (pullback.fst q.hom aV))
        (ι.op.whiskerLeft (pullback.snd q.hom aV))
        (ι.op.whiskerLeft q.hom) (ι.op.whiskerLeft aV) :=
      IsPullback.of_forall_isPullback_app fun Y =>
        (IsPullback.of_hasPullback q.hom aV).map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (ι.op.obj Y))
    refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) eW.symm (Iso.refl _)
      (by simp) (by simp) (by rfl) (by simp [← hc_eq])
  have hsqY_raw : IsPullback (ι.op.whiskerLeft (pullback.fst d.hom aV))
      (ι.op.whiskerLeft (pullback.snd d.hom aV) ≫ eW.inv) dm2.hom c := by
    have h1 : IsPullback (ι.op.whiskerLeft (pullback.fst d.hom aV))
        (ι.op.whiskerLeft (pullback.snd d.hom aV))
        (ι.op.whiskerLeft d.hom) (ι.op.whiskerLeft aV) :=
      IsPullback.of_forall_isPullback_app fun Y =>
        (IsPullback.of_hasPullback d.hom aV).map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (ι.op.obj Y))
    refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) eW.symm (Iso.refl _)
      (by simp) (by simp) (by rfl) (by simp [← hc_eq])
  have hPX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (ι.op ⋙ pullback q.hom aV) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_of_isPullback hV'0m
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S₀ hS₀ W₀)
      hV0m.isSheaf hV0m.diagonal_representable hsqX_raw
  have hPY_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (ι.op ⋙ pullback d.hom aV) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_of_isPullback hU0m
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S₀ hS₀ W₀)
      hV0m.isSheaf hV0m.diagonal_representable hsqY_raw
  let PX : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨_, hPX_alg⟩
  let PY : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨_, hPY_alg⟩
  let pX : PX ⟶ V'0m := ObjectProperty.homMk (ι.op.whiskerLeft (pullback.fst q.hom aV))
  let pW : PX.obj ⟶ yoneda.obj W₀ := ι.op.whiskerLeft (pullback.snd q.hom aV) ≫ eW.inv
  let qY : PY ⟶ Um0 := ObjectProperty.homMk (ι.op.whiskerLeft (pullback.fst d.hom aV))
  let qW : PY.obj ⟶ yoneda.obj W₀ := ι.op.whiskerLeft (pullback.snd d.hom aV) ≫ eW.inv
  let u' : yoneda.obj U₀b ⟶ PX.obj :=
    yonedaEquiv.symm ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op (yonedaEquiv aPV'))
  let v' : yoneda.obj V₀b ⟶ PY.obj :=
    yonedaEquiv.symm ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op (yonedaEquiv aPU))
  have hu'X : u' ≫ pX.hom = a := by
    apply (yonedaEquiv (F := V'0m.obj)).injective
    simp only [yonedaEquiv_comp, u', a, Equiv.apply_symm_apply]
    change (pullback.fst q.hom aV).app _ ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op _) = _
    rw [NatTrans.naturality_apply]
  have hv'Y : v' ≫ qY.hom = b := by
    apply (yonedaEquiv (F := Um0.obj)).injective
    simp only [yonedaEquiv_comp, v', b, Equiv.apply_symm_apply]
    change (pullback.fst d.hom aV).app _ ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op _) = _
    rw [NatTrans.naturality_apply]
  have hu'W : u' ≫ pW = yoneda.map uw := by
    apply (yonedaEquiv (F := yoneda.obj W₀)).injective
    apply ι.map_injective
    apply prod.hom_ext
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)) ≫ prod.fst =
          (pullback.snd q.hom aV).app (op (PV' ⨯ S₀))
            ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op (yonedaEquiv aPV')) := by
        change prod.lift _ _ ≫ prod.fst = _
        rw [prod.lift_fst]
        change (pullback.snd q.hom aV).app (op (PV' ⨯ S₀)) (yonedaEquiv (F := PX.obj) u') = _
        simp only [u', Equiv.apply_symm_apply]
      rw [h1, NatTrans.naturality_apply]
      change prod.fst ≫ (yonedaEquiv (aPV' ≫ pullback.snd q.hom aV)) = prod.map fPV' (𝟙 S₀) ≫ prod.fst
      rw [prod.map_fst]
      congr 1
      have h2 : aPV' ≫ pullback.snd q.hom aV = yoneda.map fPV' :=
        (Functor.map_preimage yoneda _).symm
      rw [h2, yonedaEquiv_yoneda_map]
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)) ≫ prod.snd =
          B.inclusion.map U₀b.hom :=
        congrArg B.inclusion.map (Over.w (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)))
      have h2 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (yoneda.map uw)) ≫ prod.snd =
          B.inclusion.map U₀b.hom := by
        rw [yonedaEquiv_yoneda_map]
        exact congrArg B.inclusion.map (Over.w uw)
      exact h1.trans h2.symm
  have hv'W : v' ≫ qW = yoneda.map vw := by
    apply (yonedaEquiv (F := yoneda.obj W₀)).injective
    apply ι.map_injective
    apply prod.hom_ext
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)) ≫ prod.fst =
          (pullback.snd d.hom aV).app (op (PU ⨯ S₀))
            ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op (yonedaEquiv aPU)) := by
        change prod.lift _ _ ≫ prod.fst = _
        rw [prod.lift_fst]
        change (pullback.snd d.hom aV).app (op (PU ⨯ S₀)) (yonedaEquiv (F := PY.obj) v') = _
        simp only [v', Equiv.apply_symm_apply]
      rw [h1, NatTrans.naturality_apply]
      change prod.fst ≫ (yonedaEquiv (aPU ≫ pullback.snd d.hom aV)) = prod.map fPU (𝟙 S₀) ≫ prod.fst
      rw [prod.map_fst]
      congr 1
      have h2 : aPU ≫ pullback.snd d.hom aV = yoneda.map fPU :=
        (Functor.map_preimage yoneda _).symm
      rw [h2, yonedaEquiv_yoneda_map]
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)) ≫ prod.snd =
          B.inclusion.map V₀b.hom :=
        congrArg B.inclusion.map (Over.w (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)))
      have h2 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (yoneda.map vw)) ≫ prod.snd =
          B.inclusion.map V₀b.hom := by
        rw [yonedaEquiv_yoneda_map]
        exact congrArg B.inclusion.map (Over.w vw)
      exact h1.trans h2.symm
  have hcEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ c :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aV hAV0 haV.etale)
  have hcSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ c :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ c
      (presheaf_restrict_of_contains_prod aV hAV0 haV.surjective)
  have huEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ u' :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aPV' hPV'0 haPV'.etale)
  have huSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ u' :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ u'
      (presheaf_restrict_of_contains_prod aPV' hPV'0 haPV'.surjective)
  have hvEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ v' :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aPU hPU0 haPU.etale)
  have hvSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ v' :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ v'
      (presheaf_restrict_of_contains_prod aPU hPU0 haPU.surjective)
  have haEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ a :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod (aPV' ≫ pullback.fst q.hom aV) hPV'0
        (MorphismProperty.comp_mem _ aPV' (pullback.fst q.hom aV) haPV'.etale
          (MorphismProperty.pullback_fst q.hom aV haV.etale)))
  have hbEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ b :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod (aPU ≫ pullback.fst d.hom aV) hPU0
        (MorphismProperty.comp_mem _ aPU (pullback.fst d.hom aV) haPU.etale
          (MorphismProperty.pullback_fst d.hom aV haV.etale)))
  exact Stacks.AlgebraicGeometry.Space.torIndependent_of_torIndependent_scheme_diagram
    B S₀ hS₀ qm2 dm2 c a uw b vw pX pW qY qW u' v' hsqX_raw hsqY_raw
    hu'X hu'W hv'Y hv'W hcEtale hcSurj haEtale hbEtale huEtale huSurj hvEtale hvSurj hScheme

/-- The comparison from a presheaf pullback to the 2-fibre product of the induced stack
morphisms is a fiberwise equivalence. -/
theorem twoFiberProduct_lift_ofPresheafMap_isFiberwiseEquiv {U₀ V₀ : AlgSpace.{u}}
    (φ : U₀.obj ⟶ V₀.obj) {AV : Scheme.{u}} (aV : yoneda.obj AV ⟶ V₀.obj) :
    let αm : StackInGroupoids.Hom (ofAlgSpace U₀) (ofAlgSpace V₀) := ofPresheafHom φ
    let βm : StackInGroupoids.Hom (schemeStack AV) (ofAlgSpace V₀) := ofPresheafHom aV
    @StackInGroupoids.Hom.IsFiberwiseEquiv
      (ofAlgSpace ⟨pullback φ aV, isAlgebraicSpace_pullback φ aV
        U₀.property (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj AV) V₀.property⟩)
      (twoFibreProductStack αm βm)
      (TauCeti.Stack.twoFiberProduct.lift αm βm
        (ofPresheafHom (pullback.fst φ aV)) (ofPresheafHom (pullback.snd φ aV))
        (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq pullback.condition)) := by
  intro αm βm
  exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_lift_ofPresheafMap_app _
      (IsPullback.of_hasPullback _ _) ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian cotangent base change for a smooth map of algebraic spaces: if `d` is
smooth, the base-change map along a Cartesian square is invertible. -/
theorem algSpaceCotangentBaseChange_isIso_of_cartesian_smooth_d
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    (hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) (ofPresheafHom d.hom))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom d.hom
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom gZ.hom
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom pr1.hom
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom q.hom
    let f₁ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂ := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θ := HodgeAtoms.Stack.etaleRingedToposTwoCellIso hV₀ hZ₀ e₀
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ δ₁ hδ₁
  refine algSpaceCotangentBaseChange_isIso_of_model_isIso d gZ pr1 q hw hcart ?_ δ₁ hδ₁
  intro S₀ B₀ hS₀ hU0m hV0m hZ0m hV'0m AU AV AV' aU haU hAU hAU0 aV haV hAV hAV0
    aV' haV' hAV' hAV'0 PU PV' aPU haPU hPU hPU0 aPV' haPV' hPV' hPV'0
  let Um0 : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S₀ hS₀ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
  let V0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S₀ hS₀ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
  let Z0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S₀ hS₀ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op ⋙ Z₀.obj, hZ0m⟩
  let V'0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S₀ hS₀ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
  let dm2 : Um0 ⟶ V0m :=
    ObjectProperty.homMk
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft d.hom)
  let gZm2 : Z0m ⟶ V'0m :=
    ObjectProperty.homMk
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft gZ.hom)
  let pr1m2 : Z0m ⟶ Um0 :=
    ObjectProperty.homMk
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft pr1.hom)
  let qm2 : V'0m ⟶ V0m :=
    ObjectProperty.homMk
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft q.hom)
  have hwmodel : pr1m2 ≫ dm2 = gZm2 ≫ qm2 := by
    apply ObjectProperty.hom_ext
    show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft pr1.hom ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft d.hom =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft gZ.hom ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.whiskerLeft q.hom
    rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
    exact congrArg _ (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
  have hpresh : IsPullback pr1m2.hom gZm2.hom dm2.hom qm2.hom :=
    IsPullback.of_forall_isPullback_app (fun Y =>
      hcart.map
        ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S₀ hS₀).op.obj Y)))
  have hpb : IsPullback pr1m2 gZm2 dm2 qm2 :=
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hpresh.w) hpresh
  have hsnd : IsRepresentableWith (HoldsViaSome @Smooth)
      (ofPresheafHom (pullback.snd d.hom aV)) := by
    have he : @CategoryTheory.Iso _
        Pseudofunctor.StrongTrans.homCategory
        ((ofPresheafHom (pullback.fst d.hom aV)).vcomp
          (ofPresheafHom d.hom))
        ((ofPresheafHom (pullback.snd d.hom aV)).vcomp (ofPresheafHom aV)) :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq pullback.condition
    have hliftEquiv := twoFiberProduct_lift_ofPresheafMap_isFiberwiseEquiv d.hom aV
    have hlift : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.lift (ofPresheafHom d.hom) (ofPresheafHom aV)
          (ofPresheafHom (pullback.fst d.hom aV))
          (ofPresheafHom (pullback.snd d.hom aV))
          (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq pullback.condition)) :=
      IsRepresentableWith.of_fiberwiseEquiv _ hliftEquiv (HoldsViaSome @Smooth)
        (fun S => by
          have h1 : MorphismProperty.ContainsIdentities (@Etale) := ⟨fun _ => inferInstance⟩
          have h2 : MorphismProperty.ContainsIdentities (@Surjective) :=
            ⟨fun _ => inferInstance⟩
          refine ⟨⟨S, 𝟙 (yoneda.obj S),
            ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj S),
             Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective
               (yoneda.obj S)⟩⟩, ?_⟩
          simpa using (inferInstance : Smooth (𝟙 S)))
    have hsnd2 : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.snd (ofPresheafHom d.hom)
          (ofPresheafHom aV)) :=
      twoFibreProductSnd_isRepresentableWith (X := ofAlgSpace U₀) (S := ofAlgSpace V₀) (H := schemeStack AV) (ofPresheafHom d.hom) (ofPresheafHom aV) hsmooth
    exact isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd (ofPresheafHom d.hom) (ofPresheafHom aV) _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq pullback.condition))
      (compositionRepresentableSmooth _ _ hlift hsnd2)
  have hfPU : Smooth (yoneda.preimage (aPU ≫ pullback.snd d.hom aV)) := by
    have haPUet : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom aPU) :=
      isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj PU)
      (G := ⟨pullback d.hom aV, isAlgebraicSpace_pullback d.hom aV
        U₀.property (AlgSpace.ofScheme.obj AV).property V₀.property⟩) aPU haPU.etale
    have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
        (ofPresheafHom (aPU ≫ pullback.snd d.hom aV)) := by
      have ecomp : ofPresheafHom (aPU ≫ pullback.snd d.hom aV) =
          (ofPresheafHom aPU).vcomp (ofPresheafHom (pullback.snd d.hom aV)) :=
        ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj PU)
          (B := ⟨pullback d.hom aV, isAlgebraicSpace_pullback d.hom aV
            U₀.property (AlgSpace.ofScheme.obj AV).property V₀.property⟩)
          (C := AlgSpace.ofScheme.obj AV) aPU (pullback.snd d.hom aV)
      rw [ecomp]
      exact compositionRepresentableEtaleSmooth _ _ haPUet hsnd
    refine smooth_of_isRepresentableWith_schemeStackMap _ ?_
    rw [HodgeAtoms.schemeStackMap_def, Functor.map_preimage]
    exact hcomp
  have hScheme : Stacks.AlgebraicGeometry.TorIndependent
      (prod.map (yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)) (𝟙 S₀))
      (prod.map (yoneda.preimage (aPU ≫ pullback.snd d.hom aV)) (𝟙 S₀)) := by
    haveI : Smooth (yoneda.preimage (aPU ≫ pullback.snd d.hom aV)) := hfPU
    haveI : Flat (prod.map (yoneda.preimage (aPU ≫ pullback.snd d.hom aV))
        (𝟙 S₀)) :=
      Stacks.CategoryTheory.MorphismProperty.prod_map @AlgebraicGeometry.Flat _ _
        (AlgebraicGeometry.instFlatOfSmooth _) (inferInstance)
    exact (Stacks.AlgebraicGeometry.torIndependent_of_flat _ _).symm
  have hTor : Stacks.AlgebraicGeometry.Space.TorIndependent V'0m.property Um0.property
      V0m.property qm2.hom dm2.hom :=
    space_torIndependent_of_scheme_prod_torIndependent d q hU0m hV0m hV'0m
      aV haV hAV0 aPU haPU hPU0 aPV' haPV' hPV'0 hScheme
  exact Stacks.AlgebraicGeometry.Space.isIso_modelCotangentBaseChangeMap hpb hTor

set_option backward.isDefEq.respectTransparency false in
/-- Total cotangent base change for a presentation map whose chart map is levelwise
smooth, over a 2-Cartesian square of stacks. -/
theorem totalBaseChangeIsIso_of_smoothSpaceHom {X S X' S' : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {f' : StackInGroupoids.Hom X' S'}
    {g : StackInGroupoids.Hom X' X} {h : StackInGroupoids.Hom S' S}
    {e : @CategoryTheory.Iso (X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp f) (f'.vcomp h)}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (Pmap : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    (hsmooth : ∀ n : SemiSimplexCategoryᵒᵖ,
      IsRepresentableWith (HoldsViaSome @Smooth)
        (ofPresheafHom ((relativeCechSquareSourceMap hS hX.isAlgebraicStack
          (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X)
          f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm).app n).hom)) :
    Pmap.TotalBaseChangeIsIso hX hX' hS hS' := by
  let diagram (Z' : StackInGroupoids.{u}) (hX'' : IsAlgebraicStack Z')
      (att : SmoothAtlas Z'.toSchPseudofunctor) :
      SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    let idZ : Z'.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hX'' idZ (stackIdentity_isRepresentable Z') att
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idZ att.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  let _ := derivedSheafLocallySmall R₁
  let _ : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X' hX'.isAlgebraicStack A'.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  let _ := derivedSheafLocallySmall R₂
  let _ : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdX' := stackIdentity_isRepresentable X'
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
  let pS := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    idX idX' hIdX hIdX' g g cellX A.source A'.source Pmap.sourceMap Pmap.sourceComm
  let qS := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
    A.base A'.base Pmap.baseMap Pmap.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
    hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
  have hw : pS ≫ d = d' ≫ qS := by
    rcases (Pmap.totalSquares hX hX' hS hS').1 with ⟨w, _⟩
    exact w
  unfold RelativeDmCotangentPresentationMap.TotalBaseChangeIsIso
  dsimp only
  refine simplicialCotangentBaseChange_isIso_of_levelwise d d' pS qS hw _ ?_ ?_
  · exact (CategoryTheory.conjugateIsoEquiv _ _).apply_symm_apply _
  · intro n _ _
    dsimp only
    have hwn : pS.app n ≫ d.app n = d'.app n ≫ qS.app n :=
      congrArg (fun m => m.app n) hw
    let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : _ ⟶ _ => InducedCategory.Hom.hom k) hwn)
    let U₀ := (diagram X hX.isAlgebraicStack A.source).obj n
    let V₀ := (diagram S hS A.base).obj n
    let U'₀ := (diagram X' hX'.isAlgebraicStack A'.source).obj n
    let V'₀ := (diagram S' hS' A'.base).obj n
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ en
    obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hV₀ hU'₀ en
    obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso d d' pS qS hw n θ
    refine ⟨δn, θ, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, ?_⟩
    let Z₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
      ⟨pullback (d.app n).hom (qS.app n).hom,
        isAlgebraicSpace_pullback (d.app n).hom (qS.app n).hom
          U₀.property V'₀.property V₀.property⟩
    let pr1 : Z₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst (d.app n).hom (qS.app n).hom)
    let gZ : Z₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd (d.app n).hom (qS.app n).hom)
    let liftHom : U'₀ ⟶ Z₀ := ObjectProperty.homMk
      (pullback.lift (pS.app n).hom (d'.app n).hom (congrArg InducedCategory.Hom.hom hwn))
    have hw1 : pr1 ≫ d.app n = gZ ≫ qS.app n :=
      InducedCategory.hom_ext pullback.condition
    have hw2raw : liftHom ≫ gZ = d'.app n :=
      InducedCategory.hom_ext (pullback.lift_snd _ _ _)
    have hw2 : liftHom ≫ gZ = d'.app n ≫ 𝟙 V'₀ :=
      hw2raw.trans (Category.comp_id _).symm
    have hp_eq : pS.app n = liftHom ≫ pr1 :=
      (InducedCategory.hom_ext (pullback.lift_fst _ _ _)).symm
    have hcartZ : IsPullback pr1.hom gZ.hom (d.app n).hom (qS.app n).hom :=
      IsPullback.of_hasPullback (d.app n).hom (qS.app n).hom
    let _ : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor))) := by
      let RZ := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)
      let MZ := SheafOfModules.{u + 1} RZ
      let _ := derivedSheafLocallySmall RZ
      exact MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso MZ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard MZ))
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (qS.app n).hom
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom gZ.hom
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom pr1.hom
    let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom liftHom.hom
    let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom ((fun k : V'₀ ⟶ V'₀ => k.hom) (𝟙 V'₀))
    let e₁c := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw1)
    let s₁c := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂c := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θc := etaleRingedToposTwoCellIso hV₀ hZ₀ e₁c
    let δ₁ := (ringedToposIsoSymm s₁c).trans (θc.trans s₂c)
    have hδ₁ : ∀ B : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app B =
          s₁c.toGeometricIso.alpha.inv.app B ≫
          θc.toGeometricIso.alpha.hom.app B ≫
          s₂c.toGeometricIso.alpha.hom.app B := by
      intro B
      simp [δ₁, Sheaf.RingedToposMorphism.Iso.trans_alpha,
        (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
    have hsmooth_d : IsRepresentableWith (HoldsViaSome @Smooth) (ofPresheafHom (d.app n).hom) := hsmooth n
    have iso1 := algSpaceCotangentBaseChange_isIso_of_cartesian_smooth_d (d.app n) gZ pr1 (qS.app n)
      hw1 hcartZ hsmooth_d δ₁ hδ₁
    let e₂e := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw2)
    let s₁e := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
    let s₂e := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
    let θe := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₂e
    let δ₂ := (ringedToposIsoSymm s₁e).trans (θe.trans s₂e)
    have hδ₂ : ∀ B : Sheaf (etaleTopology (ofAlgSpace V'₀).toSchPseudofunctor) (Type (u + 1)),
        δ₂.toGeometricIso.alpha.hom.app B =
          s₁e.toGeometricIso.alpha.inv.app B ≫
          θe.toGeometricIso.alpha.hom.app B ≫
          s₂e.toGeometricIso.alpha.hom.app B := by
      intro B
      simp [δ₂, Sheaf.RingedToposMorphism.Iso.trans_alpha,
        (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
    have hliftHom : IsEtaleSpaceHom liftHom :=
      relativeDmCotangentFlat_level_etale hX.isAlgebraicStack hX'.isAlgebraicStack
        hS hS' hcart Pmap n hwn
    have iso2 := algSpaceCotangentBaseChange_isIso_of_etale_lift
      gZ (d'.app n) liftHom (𝟙 V'₀) hw2 rfl hliftHom δ₂ hδ₂
    exact algSpaceCotangentBaseChange_isIso_of_paste
      (d.app n) gZ (d'.app n) pr1 (qS.app n) liftHom (𝟙 V'₀) (pS.app n)
      hw1 hw2 hp_eq (qS.app n) (Category.id_comp (qS.app n)).symm hwn
      δ₁ hδ₁ δ₂ hδ₂ iso1 iso2 δn hδn

end HodgeAtoms.Stack
