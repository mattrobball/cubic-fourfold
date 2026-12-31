module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.cotangent_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512


/-- The absolute target map on a given universal-curve comparison restricts
to the tautological map by a natural family of isomorphisms. -/
theorem exists_stableMapTarget_with_naturality
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ F : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct p q) (schemeStack Y.scheme),
      let S₀ := Spec (.of ℂ)
      let abs := (Over.forget S₀).op.toPseudofunctor
      let univ := universalCurveEvaluationsAndForgetting Y n β
      let U₀ := univ.1
      let F₀ := univ.2.1
      let leftF := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F)
      ∃ eF : ∀ T, leftF.app T ≅ F₀.app T,
        ∀ {a b : LocallyDiscrete (Over S₀)ᵒᵖ} (φ : a ⟶ b),
          U₀.1.map φ ◁ (eF b).hom ≫ (F₀.naturality φ).hom =
            (leftF.naturality φ).hom ≫ (eF a).hom ▷ (universalTargetCodomain Y).map φ := by
  obtain ⟨F, hF⟩ := exists_targetMap_onComparison Y n β p q iU eAbs hiU heAbs
  refine ⟨F, ?_⟩
  have ht := ((IsUniversalStableMapTargetAbsoluteLift.onComparison_iff Y n β p q iU eAbs F).mp hF).1
  let leftF := iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
    (eAbs ≫ liftStrongTrans.{1} F)
  have comparison := strongTrans_of_heq_iso_public (M := (schemeStack Y.scheme).toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) (X := leftF) (Y := universalTargetMorphism Y n β)
    (cast_heq (congrArg (fun P => (tautologicalCurve Y n β).1 ⟶ P)
      (comp_catULift_eq_universalTargetCodomain Y)) leftF) ht
  exact comparison

open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Oet[" X "]" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)


end HodgeAtoms
