module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas

/-!
# `[P/G]` has a smooth atlas

For a group scheme `G` over a scheme `S` (affine and smooth over `S`) acting on a scheme `P`
over `S`, the quotient stack `[P/G]` has a smooth atlas. This is the atlas component of the
algebraicity of `[P/G]`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- The quotient stack `[P/G]` has a smooth atlas. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin_atlas"]
theorem quotientStackByGroupScheme_isArtin_atlas (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    Nonempty (SmoothAtlas (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).X.toSchPseudofunctor) := by
  obtain ⟨hs, hu⟩ := quotientAtlasMap_isRepresentable G P
  exact ⟨⟨P.left, quotientAtlasMap G P, hs, hu⟩⟩

end HodgeAtoms.Stack
