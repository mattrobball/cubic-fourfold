module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the slice of the small étale site of a stack in groupoids over schemes over an affine
object `Y`, the unit of the adjunction between the associated sheaf of modules functor and
evaluation at the terminal object of the slice is an isomorphism: every `O_U(Y)`-module is
canonically isomorphic to the global sections of its associated sheaf on the slice over `Y`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change_unit_iso"]
theorem affineSlice_overAffine_associatedSheaf_unit_isIso (X : SchPseudofunctor.{u})
    {U : AlgebraicSpaceEtaleObject X} {Y : Over U}
    (hY : IsAffineEtaleObject Y.left) :
    IsIso (associatedSheafAdjunction
      (((structureSheaf X).over U).over Y)
      Over.mkIdTerminal.{u + 1, u + 1}).unit := by
  exact assocSecS_associatedSheaf_unit_isIso_over X U Y hY

end HodgeAtoms.Stack
