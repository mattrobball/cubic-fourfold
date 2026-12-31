module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- A section of the derived direct image evaluates at `c` if and only if its adjunct has
class `c`. -/
theorem derivedSectionEvaluatesAtClass_iff {S P : Scheme.{u}} (p : P ⟶ S) (T : P.Modules) (n : ℕ)
    (c : Cohomology T n) (ξ : derivedStructureSheaf S ⟶ R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)) :
    derivedSectionEvaluatesAtClass p T n c ξ ↔
      derivedMapHasClass T n c ((derivedPullbackStructureSheafIso p).inv ≫
        ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) _).symm ξ) :=
  ⟨fun h => derivedSectionEvaluatesAtClass.evaluation h,
    fun h => derivedSectionEvaluatesAtClass.of_evaluation h⟩

end HodgeAtoms
