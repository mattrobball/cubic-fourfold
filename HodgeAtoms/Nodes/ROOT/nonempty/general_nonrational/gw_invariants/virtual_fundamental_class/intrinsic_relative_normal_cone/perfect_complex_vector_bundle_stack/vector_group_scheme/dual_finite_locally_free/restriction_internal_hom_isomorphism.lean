module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section

open CategoryTheory

universe u

/-- For sheaves of modules on a scheme, the canonical internal-Hom comparison for restriction
    to the slice over an open subscheme is an isomorphism, for arbitrary modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism"]
theorem restriction_internal_hom_isomorphism (X : AlgebraicGeometry.Scheme.{u}) (U : X.Opens)
    (M N : X.Modules) :
    IsIso ((SheafOfModules.overIhomComparison X.sheaf U M).natTrans.app N) := by
  have h : IsIso (SheafOfModules.overIhomComparison X.sheaf U M) :=
    SheafOfModules.isIso_overIhomComparison X.sheaf U M
  exact (NatTrans.isIso_iff_isIso_app _).mp h N
