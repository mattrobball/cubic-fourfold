module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_pairing
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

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

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

/-- A strong monoidal functor commutes with internal Hom out of any object isomorphic to a
dualizable one. -/
theorem ihomComparison_isIso_of_iso_dualizable
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [MonoidalClosed C] [MonoidalClosed D] (F : C ⥤ D) [F.Monoidal]
    {P Q Q' : C} (h : ExactPairing Q Q') (e : P ≅ Q) :
    IsIso (F.ihomComparison P) := by
  letI := h
  letI : ExactPairing Q' Q := BraidedCategory.exactPairing_swap Q Q'
  letI : ExactPairing Q' P := exactPairingCongrRight e
  exact F.ihomComparison_isIso_of_exactPairing Q' P

/-- Derived pullback along any map of Deligne–Mumford stacks commutes with the dual of an
étale-locally perfect complex, with values in the pulled back structure sheaf. -/
theorem etalePerfect_internalDual_pullback_isIso
    {S T : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) (P : Db[S])
    (hP : ∃ P' : Perfect[S],
      Nonempty (P ≅ (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj)) :
    IsIso (((L(E[g,hS,hT])).ihomComparison P).app
        ((Single[S]).obj (SheafOfModules.unit (Oet[S]))) ≫
      (ihom ((L(E[g,hS,hT])).obj P)).map (etaleStructureSheafPullback g hS hT)) := by
  obtain ⟨P', ⟨e⟩⟩ := hP
  have h1 : IsIso ((L(E[g,hS,hT])).ihomComparison P) :=
    ihomComparison_isIso_of_iso_dualizable _
      (etalePerfectDualPairing S hS P'.obj P'.property) e
  have h2 := etaleStructureSheafPullback_isIso g hS hT
  infer_instance

end HodgeAtoms
