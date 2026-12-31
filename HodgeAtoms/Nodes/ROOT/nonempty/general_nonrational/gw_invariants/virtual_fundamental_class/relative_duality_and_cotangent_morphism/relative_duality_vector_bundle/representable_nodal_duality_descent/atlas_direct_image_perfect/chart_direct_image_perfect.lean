module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

/-- The pullback of a finite locally free étale module, placed in degree zero, along a map
from a scheme is the étale realization of a finite locally free Zariski module placed in
degree zero. -/
theorem etaleBundle_pullback_native_exists
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    {C : Scheme.{0}} (k : StackInGroupoids.Hom (schemeStack C) X) :
    ∃ N : C.Modules, Scheme.Modules.isFiniteLocallyFree C N ∧
      Nonempty ((J[C]).obj ((DerivedCategory.singleFunctor C.Modules 0).obj N) ≅
        (L(E[k,hX,DM[C]])).obj ((Single[X]).obj V)) := by
  let W : Mod[schemeStack C] :=
    (modulePullback (Ring[X]) (Ring[schemeStack C]) E[k,hX,DM[C]]).obj V
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack C]) W :=
    etalePullback_isFiniteLocallyFree hX V hV C k
  obtain ⟨N, hN, ⟨e⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso C W hW
  have hWqc : SheafOfModules.isQuasicoherent (Oet[schemeStack C]) W := by
    have : W.IsLocallyFree := hW.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree W
  have := (etaleZariskiQcEquivalenceData C).2.1 W hWqc
  let a : (modulePullback (zariskiLiftedCommRingSheaf.{0,1} C).1
        (Ring[schemeStack C]) (etaleZariskiRingedToposMorphism C)).obj
          ((nativeZariskiModuleLift C).obj N) ≅ W :=
    (modulePullback (zariskiLiftedCommRingSheaf.{0,1} C).1
      (Ring[schemeStack C]) (etaleZariskiRingedToposMorphism C)).mapIso e ≪≫
    asIso ((modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism C)).counit.app W)
  have : IsIso (nativeEtaleSingleComparison C 0 N) :=
    nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree N
      (nativeZariskiModuleLift_isFiniteLocallyFree N hN)
  have : IsIso (ringedToposSinglePullbackComparison E[k,hX,DM[C]] 0 V) :=
    Stack.singlePullbackIsIsoOfFiniteLocallyFree _ _ _ V hV
  exact ⟨N, hN, ⟨asIso (nativeEtaleSingleComparison C 0 N) ≪≫ (Single[schemeStack C]).mapIso a ≪≫
      (asIso (ringedToposSinglePullbackComparison E[k,hX,DM[C]] 0 V)).symm⟩⟩

/-- If `U` is a nodal scheme chart of `f : X ⟶ S` whose base is étale and surjective over
`S`, if derived direct image of the vector bundle `V` commutes with base change to `U`, and
if derived direct images of vector bundles along the family of `U` are perfect, then the
derived direct image of `V` along `f` is étale-locally perfect. -/
theorem directImage_etalePerfect_of_chart
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hbc : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((Single[X]).obj V)))
    (hperf : ∀ N : U.curve.Modules, Scheme.Modules.isFiniteLocallyFree U.curve N →
      Nodes.Concepts.schemeDerivedIsPerfect ((Stacks.Duality.derivedPushforward U.family).obj
        ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N))) :
    ∃ P' : Perfect[S], Nonempty ((R(E[f,hS,hX])).obj ((Single[X]).obj V) ≅
      (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj) := by
  have : CompactSpace U.base := U.baseCompact
  have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  have : PrestableFamily U.family := U.prestable
  have : CompactSpace U.curve :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  obtain ⟨N, hN, ⟨a⟩⟩ := etaleBundle_pullback_native_exists hX V hV U.toCurve
  have hcmp : IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N)) :=
    nativeEtaleDerivedPushforwardComparison_isIso_single U.family N hN
  refine etalePerfect_of_schemeCoverRealization hS U.toBase het hsurj _
    ((Stacks.Duality.derivedPushforward U.family).obj
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N)) (hperf N hN) ⟨?_⟩
  exact asIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((Single[X]).obj V)) ≪≫
    (R(E[schemeStackMap U.family,DM[U.base],DM[U.curve]])).mapIso a.symm ≪≫
    (asIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N))).symm

end HodgeAtoms
