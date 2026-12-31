module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a morphism `f : V ⟶ U` between affine objects of the small étale site of a
Deligne--Mumford stack, the induced map on rings of global functions is flat. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_flat_extend_scalars_adjoint_global_functions_flat"]
theorem affineSlice_extendScalars_globalFunctions_flat (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (hU : IsAffineEtaleObject U)
    (hV : IsAffineEtaleObject V) (f : V ⟶ U) :
    ((structurePresheaf X.toSchPseudofunctor).map f.op).hom.Flat := by
  obtain ⟨A, hA, ⟨eU⟩⟩ := hU
  obtain ⟨A', hA', ⟨eV⟩⟩ := hV
  obtain ⟨σU, σV, g, hg, -, hnat⟩ := affineEtaleObject_structurePresheaf_sections X hX eV eU f
  have hFlat : Flat g := by
    have := hg
    infer_instance
  have heq : ((structurePresheaf X.toSchPseudofunctor).map f.op).hom =
      σV.symm.toRingHom.comp (g.appTop.hom.comp σU.toRingHom) := by
    ext s
    apply σV.injective
    simp [hnat s]
  rw [heq]
  exact ((RingHom.Flat.of_bijective σU.bijective).comp
    (HasRingHomProperty.appTop (P := @Flat) g hFlat)).comp
      (RingHom.Flat.of_bijective σV.symm.bijective)

end HodgeAtoms.Stack
