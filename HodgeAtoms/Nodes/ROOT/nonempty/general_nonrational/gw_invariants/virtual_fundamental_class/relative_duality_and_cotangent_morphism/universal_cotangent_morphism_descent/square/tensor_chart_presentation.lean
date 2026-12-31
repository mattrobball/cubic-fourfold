module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.single_tensor_flat
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.derived_unit_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure

local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" =>
  nativeZariskiDerivedLift T ⋙ ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)
local notation "R[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The derived tensor of finite locally free coefficients in degrees zero and minus one
pulls back on a scheme chart to the étale realization of a single vector bundle. -/
@[blueprint "HodgeAtoms.Stack.nodalTensor_chartPresentation"]
theorem nodalTensor_chartPresentation
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M N : DifferentialStackModules X)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X]) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X]) N)
    {C : Scheme.{0}} (k : StackInGroupoids.Hom (schemeStack C) X) :
    ∃ (n : ℤ) (W : C.Modules), Scheme.Modules.isFiniteLocallyFree C W ∧
      Nonempty ((dmStackDerivedPullback k hX (DM[C])).obj
        (((DerivedCategory.singleFunctor.{1} (DifferentialStackModules X) 0).obj M) ⊗
          ((DerivedCategory.singleFunctor.{1} (DifferentialStackModules X) (-1)).obj N)) ≅
        (J[C]).obj ((DerivedCategory.singleFunctor C.Modules n).obj W)) := by
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  have := etaleSite_hasBinaryProducts X hX
  have hMN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X]) (M ⊗ N) :=
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X])).prop_tensor hM hN
  let S := DerivedCategory.singleFunctor.{1} (DifferentialStackModules X) 0
  let σ := (DerivedCategory.singleFunctors.{1} (DifferentialStackModules X)).shiftIso
    (1 : ℤ) (-1) 0 (by decide)
  obtain ⟨e⟩ := nonempty_derivedTensor_shift_iso R[X] (S.obj M) (S.obj N) 1
  let t := singleTensorIsoOfIsFiniteLocallyFree.{1,1} R[X] M N hM hN
  let a := tensorIso (Iso.refl (S.obj M)) (σ.app N).symm ≪≫ e ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso t.symm ≪≫ σ.app (M ⊗ N)
  let φ := inducedEtaleRingedToposMorphism k hX (DM[C])
  let L : DifferentialStackModules (schemeStack C) :=
    (modulePullback R[X] R[schemeStack C] φ).obj (M ⊗ N)
  have hL : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[schemeStack C]) L :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree R[X] R[schemeStack C] φ hMN
  have hb := singlePullbackIsIsoOfFiniteLocallyFree_deg R[X] R[schemeStack C] φ (M ⊗ N) hMN (-1)
  let b := @asIso _ _ _ _ _ hb
  obtain ⟨W, hW, ⟨w⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso C L hL
  have : L.IsLocallyFree := hL.1
  have hc := (etaleZariskiQcEquivalenceData C).2.1 L
    (SheafOfModules.instIsQuasicoherentOfIsLocallyFree L)
  let ψ := etaleZariskiRingedToposMorphism C
  let c := (@asIso _ _ _ _ _ hc).symm ≪≫
    (modulePullback _ _ ψ).mapIso w.symm
  have hd := nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree_deg W (-1)
    (nativeZariskiModuleLift_isFiniteLocallyFree W hW)
  exact ⟨-1, W, hW, ⟨(dmStackDerivedPullback k hX (DM[C])).mapIso a ≪≫ b ≪≫
    (DerivedCategory.singleFunctor.{1} (DifferentialStackModules (schemeStack C)) (-1)).mapIso c ≪≫
    (@asIso _ _ _ _ _ hd).symm⟩⟩

end HodgeAtoms.Stack
