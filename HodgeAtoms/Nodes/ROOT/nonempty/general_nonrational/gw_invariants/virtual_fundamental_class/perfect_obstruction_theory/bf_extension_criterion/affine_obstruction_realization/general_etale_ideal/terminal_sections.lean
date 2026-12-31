module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.inverse_image_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.direct_image_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.nilpotent_unit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- For a surjective closed immersion `i : S ⟶ S'` the pullback of functions from the identity
chart of `S'` to the identity chart of `S`, taken in the inverse-image structure sheaf, is
bijective and compatible with the structure map. -/
theorem thickening_pullbackSections_identity {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base) :
    Nonempty (((Morph i).geometric.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj S' (𝟙 S'))))).obj.obj (op (schemeEtaleObj S (𝟙 S)))) ∧
      ∀ p : ((Morph i).geometric.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
          (yoneda.obj (schemeEtaleObj S' (𝟙 S'))))).obj.obj (op (schemeEtaleObj S (𝟙 S))),
        Function.Bijective (cotangentPulledBackRingSections (Morph i).geometric
          (A := Struct S') (𝟙 _) p) ∧
        ∀ a : Γ(S', ⊤), (Morph i).structureMap.hom.app (op (schemeEtaleObj S (𝟙 S)))
            (cotangentPulledBackRingSections (Morph i).geometric (A := Struct S') (𝟙 _) p
              (schemeEtaleRingEquiv S' (𝟙 S') a)) =
          schemeEtaleRingEquiv S (𝟙 S) (i.appTop a) := by
  let geom := inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM S') (SchemeDM S)
  change Nonempty ((geom.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj S' (𝟙 S'))))).obj.obj (op (schemeEtaleObj S (𝟙 S)))) ∧
      ∀ p : (geom.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
          (yoneda.obj (schemeEtaleObj S' (𝟙 S'))))).obj.obj (op (schemeEtaleObj S (𝟙 S))),
        Function.Bijective (cotangentPulledBackRingSections geom (A := Struct S') (𝟙 _) p) ∧
        ∀ a : Γ(S', ⊤), (Morph i).structureMap.hom.app (op (schemeEtaleObj S (𝟙 S)))
            (cotangentPulledBackRingSections geom (A := Struct S') (𝟙 _) p
              (schemeEtaleRingEquiv S' (𝟙 S') a)) =
          schemeEtaleRingEquiv S (𝟙 S) (i.appTop a)
  obtain ⟨pt, -, hβ, -⟩ :=
    inducedEtaleInverseImage_points (schemeStackMap i) (SchemeDM S') (SchemeDM S)
  have hunit := thickening_ringedInverseImage_unit_isIso_of_surjective i hi (Struct S')
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction geom
  have h0 : IsPullback i (𝟙 S) (𝟙 S') i :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨⟨s, hs⟩, -⟩ := schemeChart_sectionPair_universal i (Scheme.Etale.mk (𝟙 S'))
    (Scheme.Etale.mk (𝟙 S)) i h0
  let p0 := pt (schemeEtaleObj S' (𝟙 S')) (schemeEtaleObj S (𝟙 S)) s
  refine ⟨⟨p0⟩, fun p => ?_⟩
  let T := geom.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
    (yoneda.obj (schemeEtaleObj S' (𝟙 S'))))
  have hU : IsTerminal (schemeEtaleObj S (𝟙 S)) := schemeEtaleObjIdentityIsTerminal S
  have := geom.preservesFiniteLimits
  have hT : IsTerminal T :=
    IsTerminal.isTerminalObj geom.L _ (IsTerminal.isTerminalObj (presheafToSheaf (Jet S')
      (Type (u + 1))) _ (IsTerminal.isTerminalObj yoneda _ (schemeEtaleObjIdentityIsTerminal S')))
  have hsub : ∀ W, Subsingleton (T.obj.obj (op W)) := fun W =>
    ((Types.isTerminalEquivUnique _) (IsTerminal.isTerminalObj
      (sheafToPresheaf (Jet S) (Type (u + 1)) ⋙ (evaluation _ _).obj (op W)) T hT)).instSubsingleton
  have hp : p = p0 := (hsub _).elim _ _
  -- evaluation at the only point of the terminal sheaf
  have heval : ∀ F : Sheaf (Jet S) (Type (u + 1)),
      Function.Bijective (fun m : T ⟶ F => m.hom.app (op (schemeEtaleObj S (𝟙 S))) p) := by
    intro F
    have hres : ∀ W (y : T.obj.obj (op W)), y = T.obj.map (hU.from W).op p :=
      fun W y => (hsub W).elim _ _
    constructor
    · intro m m' h
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      ext y
      rw [hres W.unop y]
      have h1 := NatTrans.naturality_apply m.hom (hU.from W.unop).op p
      have h2 := NatTrans.naturality_apply m'.hom (hU.from W.unop).op p
      exact h1.trans ((congrArg (F.obj.map (hU.from W.unop).op) h).trans h2.symm)
    · intro y
      let m : T ⟶ F := ⟨{
        app := fun W => TypeCat.ofHom fun _ => F.obj.map (hU.from W.unop).op y
        naturality := fun W W' f => by
          ext t
          change F.obj.map (hU.from W'.unop).op y = F.obj.map f (F.obj.map (hU.from W.unop).op y)
          have hf : (hU.from W'.unop).op = (hU.from W.unop).op ≫ f :=
            Quiver.Hom.unop_inj (hU.hom_ext _ _)
          rw [hf, F.obj.map_comp]
          rfl }⟩
      refine ⟨m, ?_⟩
      change F.obj.map (hU.from (schemeEtaleObj S (𝟙 S))).op y = y
      have h1 : hU.from (schemeEtaleObj S (𝟙 S)) = 𝟙 _ := hU.hom_ext _ _
      rw [h1, op_id, F.obj.map_id]
      rfl
  refine ⟨?_, fun a => ?_⟩
  · let Fs := (sheafCompose (Jet S) (forget CommRingCat.{u + 1})).obj
      ((ringedInverseImage geom).obj (Struct S'))
    obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv geom Fs (schemeEtaleObj S' (𝟙 S'))
    have hfun : ⇑(cotangentPulledBackRingSections geom (A := Struct S') (𝟙 _) p) =
        (fun m : T ⟶ Fs => m.hom.app (op (schemeEtaleObj S (𝟙 S))) p) ∘ e ∘
          (fun x => (adj.unit.app (Struct S')).hom.app (op (schemeEtaleObj S' (𝟙 S'))) x) := by
      funext x
      refine (evaluateDirectImageSection_ring geom (𝟙 _) p x).symm.trans ?_
      rw [Adjunction.homEquiv_id]
      exact (he _ _ _).symm
    rw [hfun]
    refine (heval Fs).comp (e.bijective.comp ?_)
    have : IsIso ((adj.unit.app (Struct S')).hom.app (op (schemeEtaleObj S' (𝟙 S')))) := by
      have : IsIso (adj.unit.app (Struct S')) := hunit
      exact NatIso.isIso_app_of_isIso ((sheafToPresheaf _ _).map (adj.unit.app (Struct S'))) _
    exact ConcreteCategory.bijective_of_isIso _
  · have h2 := (ringedInverseImage_sections_locally_pulledBack geom (Struct S')).2
      (Morph i).structureMap p (schemeEtaleRingEquiv S' (𝟙 S') a)
    refine h2.symm.trans ?_
    refine (evaluateDirectImageSection_ring geom (Morph i).structureMap p _).symm.trans ?_
    have hstr : adj.homEquiv _ _ (Morph i).structureMap =
        structureSheafRingMap (schemeStackMap i) (SchemeDM S') (SchemeDM S) :=
      Equiv.apply_symm_apply _ _
    rw [hstr, schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply, hp]
    refine (hβ _ _ s _).trans (congrArg _ ?_)
    rw [hs]
    exact representedGlobalSectionsEvaluation_transport _ _ i a

end HodgeAtoms.Stack
