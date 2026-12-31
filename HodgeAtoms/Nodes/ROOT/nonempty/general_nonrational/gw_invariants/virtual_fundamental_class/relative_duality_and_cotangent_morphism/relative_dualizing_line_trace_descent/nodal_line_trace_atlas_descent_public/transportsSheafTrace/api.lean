module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.transportsSheafTrace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.transportsSheafTrace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSheafTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.chart_projections.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- The proof of the flat-chart sheaf trace transport, with the sealed definition
of `transportsSheafTrace` unfolded inside an API file. -/
theorem nodalTraceFlatChart_aux (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (D : NodalTraceData f hX hS tr) (U : NodalSchemeChart f)
    (h : IsRepresentableWith (HoldsViaSome @Flat) U.toBase) :
    NodalTraceChartComparison.transportsSheafTrace (D := D) (D.chart U) := by
  unfold NodalTraceChartComparison.transportsSheafTrace
  constructor
  · have hπ : ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
          (nodalLineImage f hX hS D.line) ≫ D.truncation.hom =
        (HodgeAtoms.Stack.homologyToSingleAddEquiv
          (nodalLineImage f hX hS D.line) 0 D.imageLE
          ((H₀[S]).obj (nodalLineImage f hX hS D.line))).symm
          (𝟙 ((H₀[S]).obj (nodalLineImage f hX hS D.line))) := by
      apply (HodgeAtoms.Stack.homologyToSingleAddEquiv _ 0 D.imageLE _).injective
      rw [HodgeAtoms.Stack.homologyToSingleAddEquiv_apply, D.normalized]
      exact ((HodgeAtoms.Stack.homologyToSingleAddEquiv _ 0 D.imageLE
        _).apply_symm_apply _).symm
    obtain ⟨hF, hIsoTop⟩ := HodgeAtoms.Stack.derivedPullbackTopHomology_isIso
      E[U.toBase,hS,DM[U.base]] (nodalLineImage f hX hS D.line) 0 D.imageLE
    have hId : D.sheafPullbackComparison U.toBase (DM[U.base]) =
        HodgeAtoms.Stack.derivedPullbackTopHomologyMap E[U.toBase,hS,DM[U.base]]
          (nodalLineImage f hX hS D.line) 0 D.imageLE hF := by
      rw [NodalTraceData.sheafPullbackComparison_def,
        HodgeAtoms.Stack.derivedPullbackTopHomologyMap_def E[U.toBase,hS,DM[U.base]]
          (nodalLineImage f hX hS D.line) 0 D.imageLE hF]
      dsimp only
      rw [HodgeAtoms.Stack.homologyToSingleAddEquiv_apply, ← hπ]
    exact hId ▸ hIsoTop
  · letI := modulePullbackMonoidal (Oet[S]) (Oet[schemeStack U.base])
      (E[U.toBase,hS,DM[U.base]])
    have hσD : (H₀[schemeStack U.base]).map
          ((L(E[U.toBase,hS,DM[U.base]])).map D.trace) ≫
        (H₀[schemeStack U.base]).map (etaleStructureSheafPullback U.toBase hS (DM[U.base])) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[schemeStack U.base]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base]))) =
      D.sheafPullbackComparison U.toBase (DM[U.base]) ≫
        (modulePullback (Oet[S]) (Oet[schemeStack U.base])
          (E[U.toBase,hS,DM[U.base]])).map D.sheafTrace ≫
        Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[schemeStack U.base])
          (E[U.toBase,hS,DM[U.base]])) := by
      have hnatθ : (H₀[schemeStack U.base]).map ((Single[schemeStack U.base]).map
            ((modulePullback (Oet[S]) (Oet[schemeStack U.base])
              (E[U.toBase,hS,DM[U.base]])).map D.sheafTrace ≫
              Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[schemeStack U.base])
                (E[U.toBase,hS,DM[U.base]])))) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso
            (Mod[schemeStack U.base]) 0).hom.app
            (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base]))) =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso
            (Mod[schemeStack U.base]) 0).hom.app
            ((modulePullback (Oet[S]) (Oet[schemeStack U.base])
              (E[U.toBase,hS,DM[U.base]])).obj
              ((H₀[S]).obj (nodalLineImage f hX hS D.line))) ≫
          ((modulePullback (Oet[S]) (Oet[schemeStack U.base])
            (E[U.toBase,hS,DM[U.base]])).map D.sheafTrace ≫
            Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[schemeStack U.base])
              (E[U.toBase,hS,DM[U.base]]))) :=
        (DerivedCategory.singleFunctorCompHomologyFunctorIso
          (Mod[schemeStack U.base]) 0).hom.naturality _
      have hder : (L(E[U.toBase,hS,DM[U.base]])).map D.trace ≫
            etaleStructureSheafPullback U.toBase hS (DM[U.base]) =
          (L(E[U.toBase,hS,DM[U.base]])).map
              (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
                (nodalLineImage f hX hS D.line) ≫ D.truncation.hom) ≫
            ringedToposSinglePullbackComparison (E[U.toBase,hS,DM[U.base]]) 0
              ((H₀[S]).obj (nodalLineImage f hX hS D.line)) ≫
              (Single[schemeStack U.base]).map
                ((modulePullback (Oet[S]) (Oet[schemeStack U.base])
                  (E[U.toBase,hS,DM[U.base]])).map D.sheafTrace ≫
                  Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[schemeStack U.base])
                    (E[U.toBase,hS,DM[U.base]]))) := by
        rw [etaleStructureSheafPullback_def, NodalTraceData.trace_def]
        simp only [Functor.map_comp, Category.assoc]
        have hnatτ := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality_aux
          (E[U.toBase,hS,DM[U.base]]) 0 D.sheafTrace
        slice_lhs 3 4 => rw [← hnatτ]
        simp only [Category.assoc]
      slice_lhs 1 2 => rw [← Functor.map_comp]
      rw [hder, NodalTraceData.sheafPullbackComparison_def]
      simp only [Functor.map_comp, Category.assoc]
      slice_lhs 4 5 => rw [← Functor.map_comp]
      slice_lhs 4 5 => rw [← CategoryTheory.Functor.map_comp]
      slice_lhs 4 5 => rw [hnatθ]
    have hnorm : (L(E[U.toBase,hS,DM[U.base]])).map D.trace ≫
          etaleStructureSheafPullback U.toBase hS (DM[U.base]) =
        (D.chart U).image.hom ≫ U.etaleTrace tr := by
      rw [NodalTraceData.trace_def]
      exact NodalTraceChartComparison.isNormalized_transportsTrace_eq (D.normalizedChart U)
    have hRHS : (H₀[schemeStack U.base]).map
          ((D.chart U).image.hom ≫ U.etaleTrace tr) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[schemeStack U.base]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base]))) =
      (H₀[schemeStack U.base]).map ((L(E[U.toBase,hS,DM[U.base]])).map D.trace) ≫
        (H₀[schemeStack U.base]).map (etaleStructureSheafPullback U.toBase hS (DM[U.base])) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[schemeStack U.base]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base]))) := by
      rw [← hnorm]
      simp only [Functor.map_comp, Category.assoc]
    exact (hRHS.trans hσD).symm

end HodgeAtoms
