module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.finite_locally_free_descent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally free linearized étale module on a complex Deligne–Mumford stack has a finite locally free linearized right dual. -/
theorem dmLinearizedFiniteDual
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (A : DifferentialStackModules M.X)
    (ha : SheafOfModules.isFiniteLocallyFree (ringCatSheaf
      (structureSheafCommRing M.X.toSchPseudofunctor)) A)
    (l : DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht A) :
    ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧
        Nonempty (DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht B)) ∧
      Nonempty (ExactPairing A B) := by
  let := etaleSite_hasPullbacks M.X.toSchPseudofunctor
  have : A.IsLocallyFree := ha.1
  have : A.IsFinitePresentation := ha.2
  have : A.IsFiniteType := inferInstance
  let B := (ihom A).obj (𝟙_ (DifferentialStackModules M.X))
  obtain ⟨e⟩ := etaleBundle_exactPairing A ha
  let e' : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  exact ⟨B, ⟨SheafOfModules.isFiniteLocallyFree_ihom_unit A,
    dmLinearizedRightDual (B := B) hM a hG ht l⟩, ⟨e'⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a linearized étale module which becomes isomorphic to finite locally free modules on jointly surjective representable étale scheme charts, a finite locally free linearized right dual exists. -/
theorem frameAssociatedFiniteDual
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (A : DifferentialStackModules M.X)
    (l : DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht A)
    {J : Type} (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (hj : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (W : ∀ j, DifferentialStackModules (schemeStack (V j)))
    (hw : ∀ j, SheafOfModules.isFiniteLocallyFree (ringCatSheaf
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)) (W j))
    (e : ∀ j, (Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))).obj A ≅ W j) :
    ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧
        Nonempty (DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht B)) ∧
      Nonempty (ExactPairing A B) := by
  refine dmLinearizedFiniteDual hM a hG ht A ?_ l
  refine isFiniteLocallyFree_of_etaleSchemeCover_modulePullback hM A V v hv
    (jointEtaleCharts_coversTop hM V v hv hj) ?_
  intro j
  exact ObjectProperty.prop_of_iso
    (P := SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)))
    (e j).symm (hw j)

end HodgeAtoms
