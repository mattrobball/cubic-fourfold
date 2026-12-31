module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin_atlas

/-!
# Maps from schemes to `[P/G]` are representable by algebraic spaces

For a group scheme `G` over a scheme `S` (affine and smooth over `S`) acting on a scheme `P`
over `S`, every morphism from the stack of a scheme to the quotient stack `[P/G]` is
representable by algebraic spaces. This is the diagonal component of the algebraicity of
`[P/G]`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- Every map from the stack of a scheme `U` to `[P/G]` is representable by algebraic
spaces. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin_diag"]
theorem quotientStackByGroupScheme_isArtin_diag (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    ∀ (U : Scheme.{u})
      (a : StackInGroupoids.Hom (schemeStack U)
        (StackOver.ofSlice (quotientSlice G P)
          (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
          (quotientSlice_isStack G P)).X),
      IsRepresentableWith (fun _ _ _ => True) a := by
  intro U a
  obtain ⟨V⟩ := quotientStackByGroupScheme_isArtin_atlas G P
  exact (SmoothAtlas.isAlgebraicStack
    (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).X V).diagonal U a

end HodgeAtoms.Stack
