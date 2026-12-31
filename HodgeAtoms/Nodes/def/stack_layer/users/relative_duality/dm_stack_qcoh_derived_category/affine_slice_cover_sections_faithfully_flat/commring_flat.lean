module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.CategoryTheory.Sites.Over

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_flat_extend_scalars_adjoint.sheaf_flat_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_flat_extend_scalars_adjoint.global_functions_flat
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a morphism between affine objects of the small étale site of a Deligne--Mumford stack,
the restriction map of the commutative-ring-valued structure sheaf is flat. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat_commring_flat"]
theorem affineSlice_coverSections_commRing_flat (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (hU : IsAffineEtaleObject U)
    (hV : IsAffineEtaleObject V) (f : V ⟶ U) :
    ((structureSheafCommRing X.toSchPseudofunctor).obj.map f.op).hom.Flat :=
  (affineSlice_extendScalars_sheafSections_flat_iff X hX f).2
    (affineSlice_extendScalars_globalFunctions_flat X hX hU hV f)

end HodgeAtoms.Stack
