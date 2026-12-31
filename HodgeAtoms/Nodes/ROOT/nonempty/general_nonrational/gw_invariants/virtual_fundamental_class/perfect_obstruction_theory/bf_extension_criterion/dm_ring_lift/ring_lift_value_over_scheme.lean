module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.square_ring_map_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_two_cell_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp

/-!
# Values of a ring lift over a scheme

Let `q : Y ⟶ T'` be a morphism from a Deligne-Mumford stack to a scheme, `i : T ⟶ T'` a morphism of
schemes and `g : T ⟶ Y` a morphism over `T'`. A map from the inverse image on `T` of the structure
sheaf of `Y` to that of `T'`, compatible with functions on `T'`, takes the pullback to a chart of `Y`
of a function on `T'` to the restriction of that function.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "Struct" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
/-- The section of the structure sheaf over a chart given by a regular function. -/
local notation "Fn" X:max S:max U:max =>
  fun f : Γ(S, ⊤) => (toSheafify (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
    (structurePresheaf (StackInGroupoids.toSchPseudofunctor X))).app (op U)
      ((representedGlobalSectionsEvaluation S).symm f)

/-- The structure map of a morphism of Deligne-Mumford stacks takes the regular function `f` on a
chart to its pullback along the morphism of charts of a section pair. -/
private theorem structureMap_chart_function {X X' : StackInGroupoids.{u}} (g : X'.Hom X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') {S S' : Scheme.{u}}
    (v : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (w : (schemeStack S').toSchPseudofunctor.StrongTrans X'.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (p : (sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj S, v, hv⟩ hX hX').obj
      (op ⟨AlgSpace.ofScheme.obj S', w, hw⟩)) (c : S' ⟶ S) (hc : p.1 = AlgSpace.ofScheme.map c)
    (f : Γ(S, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX')
        (inducedEtaleRingedToposMorphism g hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' g ⟨AlgSpace.ofScheme.obj S, v, hv⟩).hom.app
          (op ⟨AlgSpace.ofScheme.obj S', w, hw⟩) p)
        ((Fn X S (AlgebraicSpaceEtaleObject.mk (AlgSpace.ofScheme.obj S) v hv)) f) =
      (Fn X' S' (AlgebraicSpaceEtaleObject.mk (AlgSpace.ofScheme.obj S') w hw)) (c.appTop f) := by
  obtain ⟨E, -, hval, -, hst⟩ := exists_chartFunctions.{u}
  exact (congrArg _ (hval X S v hv f).symm).trans
    ((hst X X' g hX hX' S S' v hv w hw p c hc f).trans (hval X' S' w hw (c.appTop f)))

set_option backward.isDefEq.respectTransparency false in
/-- Let `s` be a map from the inverse image along `g : T ⟶ Y` of the structure sheaf of `Y` to the
inverse image along `i : T ⟶ T'` of that of `T'`, which on functions pulled back along `q : Y ⟶ T'` is
the map given by the square `γ`. On a chart `v : A ⟶ Y` over which `q` is the morphism of schemes
`k : A ⟶ T'`, the map `s` takes the pullback along `k` of a function `f` on `T'` to the pullback of `f`
to any chart `B` of `T'`. -/
@[blueprint "ring_lift_value_over_scheme"]
theorem ringLift_value_over_scheme {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (q : Y.toSchPseudofunctor ⟶ Rep T') (g : Rep T ⟶ Y.toSchPseudofunctor)
    (γ : g ≫ q ≅ schemeStackMap i ≫ 𝟙 (Rep T'))
    (s : (ringedInverseImage (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).geometric).obj
        (Struct Y) ⟶
      (ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).geometric).obj (Struct (schemeStack T')))
    (hs : (ringedInverseImage (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).geometric).map
        (inducedEtaleRingedToposMorphism q (SchemeDM T') hY).structureMap ≫ s =
      (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism q (SchemeDM T') hY)
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
        (inducedEtaleRingedToposMorphism (𝟙 (Rep T')) (SchemeDM T') (SchemeDM T'))
        (inducedEtaleRingedToposMorphism g hY (SchemeDM T))
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso q g (SchemeDM T') hY (SchemeDM T))).trans
          ((etaleRingedToposTwoCellIso (SchemeDM T') (SchemeDM T) γ).trans
            (etaleRingedToposCompositionIso (𝟙 (Rep T')) (schemeStackMap i) (SchemeDM T')
              (SchemeDM T') (SchemeDM T))))).1)
    {A : Scheme.{u}} (v : Rep A ⟶ Y.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (k : A ⟶ T')
    (e : (show Rep A ⟶ Rep T' from schemeStackMap k) ≅ v ≫ q)
    (B : T'.Etale) (W : AlgebraicSpaceEtaleObject (Rep T))
    (τ : (sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj A, v, hv⟩ hY (SchemeDM T)).obj (op W))
    (τ' : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj (op W))
    (f : Γ(T', ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).geometric s
        ((sectionPairsToEtaleInverseImage hY (SchemeDM T) g
          ⟨AlgSpace.ofScheme.obj A, v, hv⟩).hom.app (op W) τ)
        ((Fn Y A (AlgebraicSpaceEtaleObject.mk (AlgSpace.ofScheme.obj A) v hv)) (k.appTop f)) =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric (𝟙 _)
        ((sectionPairsToEtaleInverseImage (SchemeDM T') (SchemeDM T) (schemeStackMap i)
          (Chart T' B)).hom.app (op W) τ')
        ((Fn (schemeStack T') (B.left) (Chart T' B)) (B.hom.appTop f)) := by
  obtain ⟨σ, hσ⟩ := exists_sectionPair_whole q hY v hv k e
  obtain ⟨σ', hσ'⟩ := exists_sectionPair_whole (𝟙 (Rep T')) (SchemeDM T') (Chart T' B).v
    (Chart T' B).isEtale B.hom (Bicategory.rightUnitor _).symm
  let F := (Fn (schemeStack T') T' (Chart T' (Scheme.Etale.mk (𝟙 T')))) f
  have h₁ := structureMap_chart_function q (SchemeDM T') hY _ _ v hv σ k hσ f
  have h₂ := structureMap_chart_function (𝟙 (Rep T')) (SchemeDM T') (SchemeDM T') _ _
    (Chart T' B).v (Chart T' B).isEtale σ' B.hom hσ' f
  have h₃ := cotangentPulledBackRingSections_comp
    (inducedEtaleRingedToposMorphism q (SchemeDM T') hY).geometric (𝟙 _)
    (inducedEtaleRingedToposMorphism q (SchemeDM T') hY).structureMap _ _
    ((sectionPairsToEtaleInverseImage (SchemeDM T') hY q _).hom.app (op _) σ) F
  rw [Category.id_comp] at h₃
  have h₄ := squareBaseRingMap_sectionPairs hY (SchemeDM T') (SchemeDM T) (SchemeDM T') q g
    (schemeStackMap i) (𝟙 (Rep T')) γ (Chart T' (Scheme.Etale.mk (𝟙 T')))
    ⟨AlgSpace.ofScheme.obj A, v, hv⟩ (Chart T' B) W σ τ σ' τ'
    (sectionPair_whole_eq _ (SchemeDM T) W _ _) F
  rw [← hs, cotangentPulledBackRingSections_precomp] at h₄
  refine Eq.trans ?_ (h₄.trans ?_)
  · exact congrArg (cotangentPulledBackRingSections
      (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).geometric s _) (h₁.symm.trans h₃)
  · exact congrArg (cotangentPulledBackRingSections
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric
        (𝟙 _) _) h₂

end HodgeAtoms.Stack
