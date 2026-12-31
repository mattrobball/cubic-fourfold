module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_flat.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.scheme_square
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

/-- The square-zero scheme coefficient map is canonical conormal base change. -/
theorem traceKernel_scheme_conormal
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    let e := (schemeStackMap_comp_eq a i).symm.trans
      ((congrArg schemeStackMap w).trans (schemeStackMap_comp_eq j b))
    HEq (squareZeroEtaleCoefficientMap hi hj w)
      (dmConormalBaseChange (SchemeDM T) (SchemeDM T') (SchemeDM U) (SchemeDM U')
        (schemeStackMap i) (schemeStackMap b) (schemeStackMap a) (schemeStackMap j) (eqToIso e)) := by
  intro e
  refine (traceKernel_conormal_canonical (SchemeDM T) (SchemeDM T') (SchemeDM U) (SchemeDM U')
    (schemeStackMap i) (schemeStackMap b) (schemeStackMap a) (schemeStackMap j)
    (eqToIso e) (squareZeroEtaleCoefficientMap hi hj w)).mp ?_
  have h := squareZeroEtaleCoefficientMap_class hi hj w
  rw [scheme_square_ringed_iso w] at h
  exact h

end HodgeAtoms.Stack
