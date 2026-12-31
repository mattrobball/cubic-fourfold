module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)


namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The pullback of a finite locally free étale module, placed in degree `n`, along a map
from a scheme is the étale realization of a finite locally free Zariski module placed in
degree `n`. This is the degree-`n` form of `etaleBundle_pullback_native_exists`. -/
theorem etaleBundle_pullback_native_exists_deg
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    {C : Scheme.{0}} (k : StackInGroupoids.Hom (schemeStack C) X) (n : ℤ) :
    ∃ N : C.Modules, Scheme.Modules.isFiniteLocallyFree C N ∧
      Nonempty ((J[C]).obj ((DerivedCategory.singleFunctor C.Modules n).obj N) ≅
        (L(E[k,hX,DM[C]])).obj ((DerivedCategory.singleFunctor (Mod[X]) n).obj V)) := by
  let W : Mod[schemeStack C] :=
    (modulePullback (Ring[X]) (Ring[schemeStack C]) E[k,hX,DM[C]]).obj V
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack C]) W :=
    etalePullback_isFiniteLocallyFree hX V hV C k
  obtain ⟨N, hN, ⟨e⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso C W hW
  have hWqc : SheafOfModules.isQuasicoherent (Oet[schemeStack C]) W := by
    have : W.IsLocallyFree := hW.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree W
  have hcounit : IsIso ((modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism C)).counit.app W) :=
    (etaleZariskiQcEquivalenceData C).2.1 W hWqc
  have a : (modulePullback (zariskiLiftedCommRingSheaf.{0,1} C).1
        (Ring[schemeStack C]) (etaleZariskiRingedToposMorphism C)).obj
          ((nativeZariskiModuleLift C).obj N) ≅ W :=
    (modulePullback (zariskiLiftedCommRingSheaf.{0,1} C).1
      (Ring[schemeStack C]) (etaleZariskiRingedToposMorphism C)).mapIso e ≪≫
    asIso ((modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism C)).counit.app W)
  have hsingle : IsIso (nativeEtaleSingleComparison C n N) :=
    HodgeAtoms.nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree_deg N n
      (nativeZariskiModuleLift_isFiniteLocallyFree N hN)
  haveI := hsingle
  have hsingle' : IsIso (ringedToposSinglePullbackComparison E[k,hX,DM[C]] n V) :=
    singlePullbackIsIsoOfFiniteLocallyFree_deg _ _ _ _ hV n
  haveI := hsingle'
  exact ⟨N, hN, ⟨asIso (nativeEtaleSingleComparison C n N) ≪≫
      ((DerivedCategory.singleFunctor (Mod[schemeStack C]) n).mapIso a) ≪≫
      (asIso (ringedToposSinglePullbackComparison E[k,hX,DM[C]] n V)).symm⟩⟩

end HodgeAtoms
