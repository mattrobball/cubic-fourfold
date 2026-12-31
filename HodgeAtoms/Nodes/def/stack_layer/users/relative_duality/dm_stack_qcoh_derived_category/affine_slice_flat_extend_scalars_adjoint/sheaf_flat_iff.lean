module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a Deligne--Mumford stack `X` and a morphism `f : V ⟶ U` of its small étale site, the
restriction map of the commutative-ring-valued structure sheaf along `f` is flat exactly when the
restriction map of the presheaf of global functions along `f` is flat. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_flat_extend_scalars_adjoint_sheaf_flat_iff"]
theorem affineSlice_extendScalars_sheafSections_flat_iff (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ U) :
    ((structureSheafCommRing X.toSchPseudofunctor).obj.map f.op).hom.Flat ↔
      ((structurePresheaf X.toSchPseudofunctor).map f.op).hom.Flat := by
  have hc : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) (structurePresheaf_isSheaf X)
  let ic := CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor) hc
  have hn : (structureSheafCommRing X.toSchPseudofunctor).obj.map f.op =
      ic.inv.app (op U) ≫ (structurePresheaf X.toSchPseudofunctor).map f.op ≫
        ic.hom.app (op V) := by
    exact (Iso.eq_inv_comp (ic.app (op U))).2 (ic.hom.naturality f.op).symm
  rw [hn]
  exact (RingHom.Flat.respectsIso.cancel_left_isIso (ic.inv.app (op U))
    ((structurePresheaf X.toSchPseudofunctor).map f.op ≫ ic.hom.app (op V))).trans
      (RingHom.Flat.respectsIso.cancel_right_isIso
        ((structurePresheaf X.toSchPseudofunctor).map f.op) (ic.hom.app (op V)))

end HodgeAtoms.Stack
